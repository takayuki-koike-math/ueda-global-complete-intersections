import TwistedOperators
import ANNS.ChapterI.GreeneWeyl
import ANNS.ChapterI.EllipticGramSmooth

/-! # Identifying formal adjoints by compactly supported local tests

A smooth section is determined by its weighted pairings with smooth local
tests. The only global input to this step is extension of compact tests
and agreement of the integral in a chart with the fixed metric. Integration
by parts for the actual variable coefficients is ANNS I, Hodge.System.
-/
namespace KT3
noncomputable section
open ANNS ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open Set Function MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

namespace FlatLocal
variable {n p r : ℕ} {U : Set (Chart n)} {V : Type}

theorem Weight.separate (G : Weight U r) (ho : IsOpen U)
    {u v : Chart n → Fiber r} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (ht : ∀ w : Chart n → Fiber r, ContDiffOn ℝ ∞ w U → System.CompactIn U w →
      (∫ y, gramPair (G.mat y) (u y) (w y)) = ∫ y, gramPair (G.mat y) (v y) (w y)) :
    EqOn u v U := by
  intro y hy
  apply gramPair_ext (G.frame.injective _ hy)
  intro z
  have h (l : Chart n → Fiber r) (hl : ContDiffOn ℝ ∞ l U) :
      ContinuousOn (fun x => gramPair (G.mat x) (l x) z) U :=
    (gramPair_smooth (w := fun _ => z) G.smooth (contDiffOn_pi.mp hl)
      (fun _ => contDiffOn_const)).continuousOn
  refine GreeneWu.continuous_density_eq ho (h u hu) (h v hv) ?_ hy
  intro g hg hc hs
  have hw := ht (fun x => g x • z) (hg.contDiffOn.smul contDiffOn_const)
    ⟨hc.smul_right, (tsupport_smul_subset_left g (fun _ => z)).trans hs⟩
  have he (l : Fiber r) (x : Chart n) :
      gramPair (G.mat x) l (g x • z) = gramPair (G.mat x) l z * g x := by
    simp only [gramPair,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simpa only [he,densityPair] using hw

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Local tests extend globally and the integral pairing against
a section supported in the chart is the coordinate integral. -/
structure Tests (P : L2Pairing E) (G : Weight U p) (c : E →ₗ[ℂ] Chart n → Fiber p) where
  supported : E → Prop
  smooth : ∀ u, ContDiffOn ℝ ∞ (c u) U
  extend : ∀ w : Chart n → Fiber p, ContDiffOn ℝ ∞ w U → System.CompactIn U w →
    ∃ u, supported u ∧ EqOn (c u) w U
  integral : ∀ u, supported u → ∀ w : Chart n → Fiber p,
    System.CompactIn U w → EqOn (c u) w U → ∀ x,
      P.pair x u = ∫ y, gramPair (G.mat y) (c x y) (w y)

variable {P : L2Pairing E} {Q : L2Pairing F} {G : Weight U p} {H : Weight U r}
    {c : E →ₗ[ℂ] Chart n → Fiber p} {d : F →ₗ[ℂ] Chart n → Fiber r}

/-- Recovery of the actual differential expression for the adjoint.
No pointwise formula for the adjoint or its perturbation is an input. -/
theorem Tests.adjoint (X : Tests P G c) (Y : Tests Q H d) (ho : IsOpen U)
    (T : E →ₗ[ℂ] F) (S : F →ₗ[ℂ] E) (h : ∀ u v, Q.pair (T u) v = P.pair u (S v))
    (L : System n p r 1) (hl : L.Smooth U)
    (hs : ∀ u, X.supported u → Y.supported (T u))
    (hd : ∀ u, EqOn (d (T u)) (L.act (c u)) U) (v : F) :
    EqOn (c (S v)) ((L.dagger G.mat H.mat).act (d v)) U := by
  apply G.separate ho (X.smooth _)
    (System.smooth_act ho (hl.dagger ho G.frame H.frame) (Y.smooth v))
  intro w hw hc
  obtain ⟨u,hu,he⟩ := X.extend w hw hc
  have h₁ := X.integral u hu w hc he (S v)
  have h₂ := Y.integral (T u) (hs u hu) (L.act w) (hc.apply L)
    ((hd u).trans (L.locality ho he)) v
  rw [← h₁, ← System.dagger_integral hl ho G.frame H.frame (Y.smooth v) hw (.inr hc),
    ← h₂, ← P.symmetry (S v) u, ← Q.symmetry v (T u), h]

theorem Tests.starOp (X : Tests P G c) (Y : Tests Q H d) (ho : IsOpen U)
    (T W : E →ₗ[ℂ] F) (S : F →ₗ[ℂ] E) (h : ∀ u v, Q.pair ((T-W) u) v = P.pair u (S v))
    (L : Pencil V U p r) (a : V)
    (hs : ∀ u, X.supported u → Y.supported ((T-W) u))
    (hd : ∀ u, EqOn (d (T u)) (L.base.act (c u)) U)
    (hw : ∀ u y, y ∈ U → ∀ i, d (W u) y i = ∑ k, L.wedge a y i k * c u y k)
    (v : F) : EqOn (c (S v)) ((L.starOp G H a).act (d v)) U := by
  apply X.adjoint Y ho (T-W) S h (L.op a) (L.op_smooth a) hs _ v
  intro u y hy
  funext i
  rw [Pencil.op_act, ← hw u y hy i, ← hd u hy, LinearMap.sub_apply, map_sub]
  rfl

end FlatLocal

open ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped Manifold
variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

def middleCoordinates (j : C.Index) : C.compatible →ₗ[ℂ] (Fin n → ℝ) → Fin r → ℂ where
  toFun u := C.coordinateValue u j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E Z V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup V] [Module ℂ V] {D : DolbeaultComplex E C.compatible Z}
    (A : FlatTwist D V)

/-- Construct the chart description used by the global operator solely
from the forward maps, support, and the integral metric on local tests. -/
def TwistedFrames.ofTests (p t : ℕ)
    (M : ∀ j, FlatLocal.Model V (C.chart j).target p r t)
    (c : C.Index → E →ₗ[ℂ] (Fin n → ℝ) → Fin p → ℂ)
    (e : C.Index → Z →ₗ[ℂ] (Fin n → ℝ) → Fin t → ℂ)
    (L : ∀ j, FlatLocal.Tests D.prev (M j).prev (c j))
    (N : ∀ j, FlatLocal.Tests D.mid (M j).mid (middleCoordinates C j))
    (R : ∀ j, FlatLocal.Tests D.next (M j).next (e j))
    (hd : ∀ u j, EqOn (C.coordinateValue (D.d u) j)
      ((M j).d.base.act (c j u)) (C.chart j).target)
    (hδ : ∀ u j, EqOn (e j (D.δ u))
      ((M j).δ.base.act (C.coordinateValue u j)) (C.chart j).target)
    (hw : ∀ a u j y, y ∈ (C.chart j).target → ∀ i,
      C.coordinateValue (A.w a u) j y i = ∑ k, (M j).d.wedge a y i k * c j u y k)
    (hv : ∀ a u j y, y ∈ (C.chart j).target → ∀ i,
      e j (A.v a u) y i = ∑ k, (M j).δ.wedge a y i k * C.coordinateValue u j y k)
    (h₁ : ∀ a j u, (L j).supported u → (N j).supported ((A.twisted a).d u))
    (h₂ : ∀ a j u, (N j).supported u → (R j).supported ((A.twisted a).δ u)) :
    TwistedFrames C A where
  p := p
  t := t
  model := M
  prev := c
  next := e
  d := hd
  δ := hδ
  w := hw
  v := hv
  dStar a u j := (L j).starOp (N j) (C.chart j).open_target D.d (A.w a)
    (A.twisted a).dStar (A.twisted a).adjoint (M j).d a (h₁ a j)
    (fun x => hd x j) (fun x => hw a x j) u
  δStar a u j := (N j).starOp (R j) (C.chart j).open_target D.δ (A.v a)
    (A.twisted a).δStar (A.twisted a).adjointNext (M j).δ a (h₂ a j)
    (fun x => hδ x j) (fun x => hv a x j) u

end
end KT3

#print axioms KT3.FlatLocal.Weight.separate
#print axioms KT3.FlatLocal.Tests.adjoint
#print axioms KT3.TwistedFrames.ofTests
