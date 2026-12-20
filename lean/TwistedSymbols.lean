import ANNS.ChapterI.HodgeFirstOrder
import ANNS.ChapterI.HodgeWeightedSymbol
import Mathlib.Algebra.Exact.Basic

/-! # Local matrices of a Dolbeault Laplacian under a change of connection

The two differentials may be rectangular. The formal adjoints differentiate
the full metric density. A perturbation of order zero leaves all four
first-order symbols unchanged. Exactness of the two exterior symbols in
the middle degree implies injectivity of the resulting Laplace symbol.
-/
namespace KT3.FlatLocal
noncomputable section
open ANNS ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open Set Function
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 190000

variable {n p r t : ℕ} {U : Set (Chart n)} {V : Type}

/-- Hermitian density in one frame, including the volume form. -/
structure Weight (U : Set (Chart n)) (r : ℕ) where
  mat : Chart n → Block r
  smooth : ∀ a b, ContDiffOn ℝ ∞ (fun y => mat y a b) U
  positive : ∀ y ∈ U, PositiveBlock (mat y)

theorem Weight.frame (G : Weight U r) : FrameWeight U G.mat :=
  ⟨G.smooth, fun y hy => (G.positive y hy).injective⟩

theorem Weight.definite (G : Weight U r) {y : Chart n} (hy : y ∈ U) {u : Fiber r}
    (h : gramPair (G.mat y) u u = 0) : u = 0 := by
  by_contra hu
  have ht := G.positive y hy u hu
  rw [h, Complex.zero_re] at ht
  exact lt_irrefl _ ht

/-- Base differential and the matrix of multiplication by a one-form.
No parameter regularity is required of the local coefficient functions. -/
structure Pencil (V : Type) (U : Set (Chart n)) (p r : ℕ) where
  base : System n p r 1
  base_smooth : base.Smooth U
  wedge : V → Chart n → Fin r → Fin p → ℂ
  smooth : ∀ a i j, ContDiffOn ℝ ∞ (fun x => wedge a x i j) U

namespace Pencil
variable (P : Pencil V U p r) (G : Weight U p) (H : Weight U r)

/-- Lowering an order-zero coefficient to a term of a first-order system
makes its order-one symbol definitionally zero. -/
def perturb (a : V) : System n p r 1 where
  part i j := .lower Nat.zero_lt_one (.coeff (fun x => -P.wedge a x i j))

def op (a : V) : System n p r 1 := P.base.plus (P.perturb a)

def starOp (a : V) : System n r p 1 := (P.op a).dagger G.mat H.mat

theorem op_smooth (a : V) : (P.op a).Smooth U :=
  P.base_smooth.plus fun i j => (P.smooth a i j).neg

theorem star_smooth (hU : IsOpen U) (a : V) : (P.starOp G H a).Smooth U :=
  (P.op_smooth a).dagger hU G.frame H.frame

theorem op_act (a : V) (v : Chart n → Fiber p) (y : Chart n) (i : Fin r) :
    (P.op a).act v y i = P.base.act v y i - ∑ j, P.wedge a y i j * v y j := by
  rw [op,System.plus_act]
  simp only [Pi.add_apply, perturb, System.act, Op.act, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem symbol (a : V) (y ξ : Chart n) (u : Fiber p) :
    (P.op a).principal y ξ u = P.base.principal y ξ u := by
  rw [op,System.plus_principal]
  rw [add_eq_left]
  funext i
  simp [perturb,System.principal,Op.principal]

theorem star_symbol (a : V) {y : Chart n} (hy : y ∈ U) (ξ : Chart n) (u : Fiber r) :
    (P.starOp G H a).principal y ξ u = (P.base.dagger G.mat H.mat).principal y ξ u := by
  apply gramPair_ext (G.frame.injective y hy)
  intro v
  rw [starOp,System.dagger_symbol _ G.frame _ hy,System.dagger_symbol _ G.frame _ hy,
    P.symbol]

end Pencil

/-- A pair of consecutive local operators. Only the symbols of the base
differentials have to give an exact sequence at nonzero real covectors. -/
structure Model (V : Type) (U : Set (Chart n)) (p r t : ℕ) where
  prev : Weight U p
  mid : Weight U r
  next : Weight U t
  d : Pencil V U p r
  δ : Pencil V U r t
  exact : ∀ y ∈ U, ∀ ξ : Chart n, ξ ≠ 0 →
    Function.Exact (d.base.principal y ξ) (δ.base.principal y ξ)

namespace Model
variable (M : Model V U p r t)

def matrix (a b : V) : System n r r 2 :=
  ((M.d.op a).comp (M.d.starOp M.prev M.mid b)).plus
    ((M.δ.starOp M.mid M.next b).comp (M.δ.op a))

theorem smooth (hU : IsOpen U) (a b : V) : (M.matrix a b).Smooth U :=
  ((M.d.op_smooth a).comp (M.d.star_smooth M.prev M.mid hU b)).plus
    ((M.δ.star_smooth M.mid M.next hU b).comp (M.δ.op_smooth a))

def principal (y ξ : Chart n) (u : Fiber r) : Fiber r :=
  M.d.base.principal y ξ ((M.d.base.dagger M.prev.mat M.mid.mat).principal y ξ u) +
    (M.δ.base.dagger M.mid.mat M.next.mat).principal y ξ (M.δ.base.principal y ξ u)

theorem fixed_principal (a b : V) {y : Chart n} (hy : y ∈ U) (ξ : Chart n) (u : Fiber r) :
    (M.matrix a b).principal y ξ u = M.principal y ξ u := by
  rw [matrix,System.plus_principal,System.comp_principal,System.comp_principal,
    M.d.symbol, M.δ.symbol, M.d.star_symbol _ _ _ hy, M.δ.star_symbol _ _ _ hy]
  rfl

/-- Exactness and the two weighted adjoint identities force trivial kernel.
The two summands have orthogonal images, by exactness. -/
theorem principal_kernel {y : Chart n} (hy : y ∈ U) {ξ : Chart n} (hξ : ξ ≠ 0)
    (u : Fiber r) (hu : M.principal y ξ u = 0) : u = 0 := by
  let P := M.d.base.principal y ξ
  let Q := M.δ.base.principal y ξ
  let R := (M.d.base.dagger M.prev.mat M.mid.mat).principal y ξ
  let S := (M.δ.base.dagger M.mid.mat M.next.mat).principal y ξ
  have ad (v : Fiber p) :
      gramPair (M.prev.mat y) (R u) v = -gramPair (M.mid.mat y) u (P v) :=
    System.dagger_symbol _ M.prev.frame _ hy ξ u v
  have ae (v : Fiber r) :
      gramPair (M.mid.mat y) (S (Q u)) v = -gramPair (M.next.mat y) (Q u) (Q v) :=
    System.dagger_symbol _ M.mid.frame _ hy ξ (Q u) v
  have he : Function.Exact P Q := M.exact y hy ξ hξ
  have hz : P (R u) + S (Q u) = 0 := hu
  have hq : Q (P (R u)) = 0 := (he _).mpr ⟨_,rfl⟩
  have hp : P (R u) = 0 := by
    apply M.mid.definite hy
    have h := ae (P (R u))
    rw [hq,gramPair_zero,neg_zero,eq_neg_of_add_eq_zero_right hz] at h
    simpa only [gramPair,map_neg,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_eq_zero] using h
  have hs : S (Q u) = 0 := by rwa [hp,zero_add] at hz
  have hq' : Q u = 0 := by
    apply M.next.definite hy
    have h := ae u
    rw [hs] at h
    simpa [gramPair] using h.symm
  have hr : R u = 0 := by
    apply M.prev.definite hy
    rw [ad,hp,gramPair_zero,neg_zero]
  obtain ⟨v,hv⟩ := (he u).mp hq'
  apply M.mid.definite hy
  have h := ad v
  rw [hv,hr] at h
  simpa [gramPair] using h.symm

end Model
end
end KT3.FlatLocal
#print axioms KT3.FlatLocal.Model.fixed_principal
#print axioms KT3.FlatLocal.Model.principal_kernel
