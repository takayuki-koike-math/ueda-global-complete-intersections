import GreenCorrection
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # The flatly twisted Dolbeault complex of Proposition 4.1

The wedge terms are conjugate-linear in the holomorphic parameter.
We derive complex linearity of their adjoints and the full adjoint
variation from the defining integral identities. The two parameters
in the mixed Laplacian distinguish differentiation from its adjoint.
-/

namespace KT3
noncomputable section
open Function
set_option maxHeartbeats 750000

variable {E F Z V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup Z] [Module ℂ Z]

theorem L2Pairing.ext_right (P : L2Pairing E) {x y : E}
    (h : ∀ u, P.pair u x = P.pair u y) : x = y := by
  apply sub_eq_zero.mp
  apply P.definite
  rw [map_sub, h, sub_self, Complex.zero_re]

section
variable [AddCommGroup V] [Module ℂ V] (P : L2Pairing E) (Q : L2Pairing F)
    (W : V →ₗ⋆[ℂ] E →ₗ[ℂ] F)
    (h : ∀ a y, ∃ x, ∀ u, Q.pair (W a u) y = P.pair u x)

/-- No linearity of the adjoint in either variable is assumed. -/
def L2Pairing.wedgeAdjoint : V →ₗ[ℂ] F →ₗ[ℂ] E where
  toFun a :=
    { toFun := fun y => (h a y).choose
      map_add' := by
        intro y z
        apply P.ext_right
        intro u
        rw [map_add, ← (h a (y+z)).choose_spec, ← (h a y).choose_spec,
          ← (h a z).choose_spec, map_add]
      map_smul' := by
        intro c y
        change (h a (c • y)).choose = c • (h a y).choose
        apply P.ext_right
        intro u
        rw [map_smul, ← (h a (c • y)).choose_spec, ← (h a y).choose_spec, map_smul] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro y
    change (h (a+b) y).choose = (h a y).choose + (h b y).choose
    apply P.ext_right
    intro u
    rw [(P.pair u).map_add, ← (h (a+b) y).choose_spec, ← (h a y).choose_spec,
      ← (h b y).choose_spec, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro y
    change (h (c • a) y).choose = c • (h a y).choose
    apply P.ext_right
    intro u
    rw [(P.pair u).map_smul, ← (h (c • a) y).choose_spec, ← (h a y).choose_spec,
      W.map_smulₛₗ, LinearMap.smul_apply, Q.pair.map_smulₛₗ, LinearMap.smul_apply,
      starRingEnd_self_apply]

/-- Data of a closed conjugate one-form acting on two adjacent degrees.
The third and fourth laws express the Leibniz rule for closed forms and
alternation of wedge multiplication. -/
structure FlatTwist (D : DolbeaultComplex E F Z) (V : Type) [AddCommGroup V] [Module ℂ V] where
  w : V →ₗ⋆[ℂ] E →ₗ[ℂ] F
  v : V →ₗ⋆[ℂ] F →ₗ[ℂ] Z
  closed : ∀ a x, D.δ (w a x) = -v a (D.d x)
  alternating : ∀ a x, v a (w a x) = 0
  wAdj : ∀ a y, ∃ x, ∀ u, D.mid.pair (w a u) y = D.prev.pair u x
  vAdj : ∀ a y, ∃ x, ∀ u, D.next.pair (v a u) y = D.mid.pair u x

namespace FlatTwist
variable {D : DolbeaultComplex E F Z} (A : FlatTwist D V)

def wStar := D.prev.wedgeAdjoint D.mid A.w A.wAdj
def vStar := D.mid.wedgeAdjoint D.next A.v A.vAdj

theorem adjoint (a : V) (x : E) (y : F) :
    D.mid.pair (A.w a x) y = D.prev.pair x (A.wStar a y) :=
  (A.wAdj a y).choose_spec x

theorem adjointNext (a : V) (x : F) (y : Z) :
    D.next.pair (A.v a x) y = D.mid.pair x (A.vStar a y) :=
  (A.vAdj a y).choose_spec x

def twisted (a : V) : DolbeaultComplex E F Z where
  prev := D.prev
  mid := D.mid
  next := D.next
  d := D.d - A.w a
  δ := D.δ - A.v a
  dStar := D.dStar - A.wStar a
  δStar := D.δStar - A.vStar a
  complex x := by
    simp only [LinearMap.sub_apply,map_sub,D.complex,A.closed,A.alternating]
    abel
  adjoint x y := by
    rw [LinearMap.sub_apply,map_sub,LinearMap.sub_apply,D.adjoint,A.adjoint,
      LinearMap.sub_apply,map_sub]
  adjointNext x y := by
    rw [LinearMap.sub_apply,map_sub,LinearMap.sub_apply,D.adjointNext,A.adjointNext,
      LinearMap.sub_apply,map_sub]

theorem twisted_zero : A.twisted 0 = D := by
  unfold twisted
  simp only [map_zero, sub_zero]

theorem wedge_at (x : E) : ∃ b : V →ₗ⋆[ℂ] F, ∀ a, (A.twisted a).d x = D.d x - b a := by
  let b : V →ₗ⋆[ℂ] F :=
    { toFun := fun a => A.w a x
      map_add' := by intro a c; rw [map_add, LinearMap.add_apply]
      map_smul' := by intro c a; rw [A.w.map_smulₛₗ, LinearMap.smul_apply] }
  exact ⟨b,fun _ => rfl⟩

/-- The formal adjoint is uniquely forced by the metric identity. -/
theorem adjoint_variation (a : V) (L : F →ₗ[ℂ] E)
    (h : ∀ x y, D.mid.pair ((A.twisted a).d x) y = D.prev.pair x (L y)) :
    L = D.dStar - A.wStar a := by
  apply LinearMap.ext
  intro y
  exact D.prev.ext_right fun x => (h x y).symm.trans ((A.twisted a).adjoint x y)

/-- Composition in the two orders, keeping independent parameters. -/
def mixed (a b : V) : F →ₗ[ℂ] F :=
  (A.twisted a).d.comp (A.twisted b).dStar +
    (A.twisted b).δStar.comp (A.twisted a).δ

theorem mixed_self (a : V) : A.mixed a a = (A.twisted a).laplacian := rfl

theorem mixed_left (a b : V) (x : F) :
    A.mixed 0 b x - A.mixed a b x =
      A.w a ((A.twisted b).dStar x) + (A.twisted b).δStar (A.v a x) := by
  simp only [mixed, twisted_zero, LinearMap.add_apply, LinearMap.comp_apply]
  change _ - ((D.d - A.w a) _ + (A.twisted b).δStar ((D.δ - A.v a) x)) = _
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
  abel

theorem mixed_right (a b : V) (x : F) :
    A.mixed a 0 x - A.mixed a b x =
      (A.twisted a).d (A.wStar b x) + A.vStar b ((A.twisted a).δ x) := by
  simp only [mixed, twisted_zero, LinearMap.add_apply, LinearMap.comp_apply]
  change _ - ((A.twisted a).d ((D.dStar - A.wStar b) x) + (D.δStar - A.vStar b) _) = _
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
  abel

end FlatTwist
end

namespace FlatTwist
variable {D : DolbeaultComplex E F Z}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {U W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (A : FlatTwist D V)
    (inc : F →ₗ[ℂ] U) (out : F →ₗ[ℂ] W) (dense : DenseRange inc)
    (L : V → V → U →L[ℂ] W)
    (hL : ∀ a b x, L a b (inc x) = out (A.mixed a b x))

private theorem agree (p q : U →L[ℂ] W) (d : DenseRange inc)
    (h : ∀ x, p (inc x) = q (inc x)) : p = q :=
  ContinuousLinearMap.ext fun x => d.induction_on x (isClosed_eq p.continuous q.continuous) h

include hL dense in
/-- Pointwise extensions of all mixed operators suffice for operator norm
continuity. There is no uniformity assumption on their norms. -/
theorem continuous_mixed : Continuous (fun a => L a a) := by
  have hl (b : V) : Continuous (fun a => L a b) := by
    let l : V →ₗ⋆[ℂ] U →L[ℂ] W :=
      { toFun := fun a => L 0 b - L a b
        map_add' := by
          intro a c
          apply agree inc _ _ dense
          intro x
          simp only [add_apply,sub_apply,hL,
            ← map_sub,A.mixed_left,map_add,LinearMap.add_apply]
          abel
        map_smul' := by
          intro c a
          apply agree inc _ _ dense
          intro x
          simp only [sub_apply,smul_apply,hL,
            ← map_sub,A.mixed_left,A.w.map_smulₛₗ,A.v.map_smulₛₗ,LinearMap.smul_apply,
            map_smul,← smul_add] }
    have hl' : Continuous (fun a => L 0 b - L a b) := DolbeaultComplex.continuous_twist l
    have ht : Continuous (fun a => L 0 b - (L 0 b - L a b)) := continuous_const.sub hl'
    simpa only [sub_sub_cancel] using ht
  let r (a : V) : V →ₗ[ℂ] U →L[ℂ] W :=
    { toFun := fun b => L a 0 - L a b
      map_add' := by
        intro b c
        apply agree inc _ _ dense
        intro x
        simp only [add_apply,sub_apply,hL,
          ← map_sub,A.mixed_right,map_add,LinearMap.add_apply]
        abel
      map_smul' := by
        intro c b
        apply agree inc _ _ dense
        intro x
        simp only [sub_apply,smul_apply,hL,
          ← map_sub,A.mixed_right,map_smul,LinearMap.smul_apply,← smul_add,RingHom.id_apply] }
  let e := Module.finBasis ℂ V
  have he (a : V) : L a a = L a 0 - ∑ i, e.coord i a • (L a 0 - L a (e i)) := by
    have h : r a a = ∑ i, e.coord i a • r a (e i) := by
      calc
        r a a = r a (∑ i, (e.repr a) i • e i) := by rw [e.sum_repr]
        _ = _ := by simp only [map_sum,map_smul,Module.Basis.coord_apply]
    change L a a = L a 0 - ∑ i, e.coord i a • r a (e i)
    rw [← h]
    exact (sub_sub_cancel _ _).symm
  rw [funext he]
  exact (hl 0).sub (continuous_finsetSum _ fun i _ =>
    (e.coord i).continuous_of_finiteDimensional.smul ((hl 0).sub (hl (e i))))

end FlatTwist
end
end KT3

#print axioms KT3.FlatTwist.twisted
#print axioms KT3.FlatTwist.adjoint_variation
#print axioms KT3.FlatTwist.continuous_mixed
