import AnnsDolbeaultExact
import TwistedDolbeault
import ANNS.ChapterIII.FormScalarAction
import ANNS.ChapterIII.LocalAnticommute

/-! # The actual wedge by a closed (0,1)-form in the ANNS complex

The display components of the scalar form are conjugate-linear in the
parameter. The same scalar form acts in each of the two adjacent degrees
of the canonical twist. The graded Leibniz rule and alternation are
proved on the ANNS bundle-valued forms before changing presentations.
-/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection

namespace KT3
noncomputable section
open CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r q : ℕ}
    {B : HolBundle.Object A r} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- In the notation of the paper, the forms are the conjugates of the lifted
holomorphic one-forms, in the displays of the dual bundle. -/
structure AntiParameter (B : HolBundle.Object A r) (V : Type) [AddCommGroup V] [Module ℂ V] where
  form : V → (dualPresentation B).BaseForm ⊤
  typed : ∀ a j, (form a).val j ∈ degree j.val.domain 0 1
  closed : ∀ a j, onForms j.val.domain .anti ((form a).val j) = 0
  add : ∀ a b j, (form (a+b)).val j = (form a).val j + (form b).val j
  smul : ∀ (c : ℂ) a j, (form (c • a)).val j = (starRingEnd ℂ) c • (form a).val j

namespace AntiParameter
variable (T : AntiParameter B V)

def wedge (n q : ℕ) :
    V →ₗ⋆[ℂ] (dualPresentation B).Form ⊤ n q →ₗ[ℂ] (dualPresentation B).Form ⊤ n (q+1) where
  toFun a :=
    { toFun := fun u =>
        ⟨((T.form a).wedge ((dualPresentation B).asMixed ⊤ n q u)).val,
          ((T.form a).wedge ((dualPresentation B).asMixed ⊤ n q u)).property, by
            intro j hj i
            have h := wedge_degree (T.typed a ⟨j,hj⟩) (Form.degree u j hj i)
            rw [Nat.zero_add,Nat.add_comm 1 q] at h
            exact h⟩
      map_add' := fun u v => Form.ext fun j hj i =>
        mul_add ((T.form a).val ⟨j,hj⟩) (u.val ⟨j,hj⟩ i) (v.val ⟨j,hj⟩ i)
      map_smul' := fun c u => Form.ext fun j hj i =>
        mul_smul_comm c ((T.form a).val ⟨j,hj⟩) (u.val ⟨j,hj⟩ i) }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro u
    apply Form.ext
    intro j hj i
    change (T.form (a+b)).val ⟨j,hj⟩ * u.val ⟨j,hj⟩ i = _
    rw [T.add,add_mul]
    rfl
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro u
    apply Form.ext
    intro j hj i
    change (T.form (c • a)).val ⟨j,hj⟩ * u.val ⟨j,hj⟩ i = _
    rw [T.smul,smul_mul_assoc]
    rfl

theorem wedge_closed (a : V) (u : (dualPresentation B).Form ⊤ n q) :
    (dualPresentation B).dbar ⊤ n (q+1) (T.wedge n q a u) =
      -T.wedge n (q+1) a ((dualPresentation B).dbar ⊤ n q u) := by
  apply Form.ext
  intro j hj i
  let k : (dualPresentation B).Inside ⊤ := ⟨j,hj⟩
  change onForms j.domain .anti ((T.form a).val k * u.val k i) =
    -((T.form a).val k * onForms j.domain .anti (u.val k i))
  rw [one_leibniz _ (anti_one (T.typed a k)),T.closed,zero_mul,zero_sub]

theorem wedge_square (a : V) (u : (dualPresentation B).Form ⊤ n q) :
    T.wedge n (q+1) a (T.wedge n q a u) = 0 := by
  apply Form.ext
  intro j hj i
  let k : (dualPresentation B).Inside ⊤ := ⟨j,hj⟩
  let f := (T.form a).val k
  have h : OneForm f := anti_one (T.typed a k)
  have hz : (2 : ℂ) • (f*f) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (one_swap h h)
  change f * (f * u.val k i) = 0
  rw [← mul_assoc,(smul_eq_zero.mp hz).resolve_left (by norm_num),zero_mul]

variable {E F Z : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup Z] [Module ℂ Z] {D : DolbeaultComplex E F Z}
    (R : DolbeaultRead D B n q)

private def transfer {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (L : E ≃ₗ[ℂ] U) (M : F ≃ₗ[ℂ] W) (T : V →ₗ⋆[ℂ] U →ₗ[ℂ] W) :
    V →ₗ⋆[ℂ] E →ₗ[ℂ] F where
  toFun a := M.symm.toLinearMap.comp ((T a).comp L.toLinearMap)
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro u
    change M.symm (T (a+b) (L u)) = M.symm (T a (L u)) + M.symm (T b (L u))
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro u
    change M.symm (T (c • a) (L u)) = (starRingEnd ℂ) c • M.symm (T a (L u))
    rw [T.map_smulₛₗ,LinearMap.smul_apply,map_smul]

def prevAction : V →ₗ⋆[ℂ] E →ₗ[ℂ] F := transfer R.prev R.mid (T.wedge n q)
def midAction : V →ₗ⋆[ℂ] F →ₗ[ℂ] Z := transfer R.mid R.next (T.wedge n (q+1))

theorem read_prev (a : V) (x : E) :
    R.mid (T.prevAction R a x) = T.wedge n q a (R.prev x) :=
  R.mid.apply_symm_apply _

theorem read_mid (a : V) (x : F) :
    R.next (T.midAction R a x) = T.wedge n (q+1) a (R.mid x) :=
  R.next.apply_symm_apply _

def twist
    (h₁ : ∀ a y, ∃ x, ∀ u, D.mid.pair (T.prevAction R a u) y = D.prev.pair u x)
    (h₂ : ∀ a y, ∃ x, ∀ u, D.next.pair (T.midAction R a u) y = D.mid.pair u x) :
    FlatTwist D V where
  w := T.prevAction R
  v := T.midAction R
  closed a x := by
    apply R.next.injective
    rw [R.read_δ,T.read_prev,map_neg,T.read_mid,R.read_d,T.wedge_closed]
  alternating a x := by
    apply R.next.injective
    rw [T.read_mid,T.read_prev,T.wedge_square,map_zero]
  wAdj := h₁
  vAdj := h₂

end AntiParameter
end
end KT3

#print axioms KT3.AntiParameter.wedge
#print axioms KT3.AntiParameter.wedge_closed
#print axioms KT3.AntiParameter.wedge_square
#print axioms KT3.AntiParameter.twist
