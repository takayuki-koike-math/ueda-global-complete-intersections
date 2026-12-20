import MixedSection
import ANNS.ChapterIII.FlatDisplayBall
import KahlerPullback
import TubeFrame

/-! # The closed one-form of type (1,0) and its conjugate in real coordinates -/

namespace KT3.KahlerOne
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {Y : TopCat.{0}} {A : Atlas Y} {n : ℕ}

open Bidegree Bidegree.FiberHodge ExteriorAlgebra Matrix
open scoped ComplexConjugate
open ANNS.ScalarExteriorProduct

private theorem letter_value (w : Letters n) (v : Fin 1 → H n) :
    Frame.realize 1 (ι ℂ w) v = Frame.evalOne (v 0) w := by
  have h : v = fun _ => v 0 := funext fun j => congrArg v (Subsingleton.elim _ _)
  rw [h]
  exact readAlt_one (ContinuousLinearEquiv.refl ℝ (H n)) w _

theorem hol_type_value {a : Alg n} (ha : ofType 1 0 a) (v : Fin 1 → H n) (c : ℂ) :
    Frame.realize 1 a (fun j => c • v j) = c • Frame.realize 1 a v ∧
      Frame.realize 1 (barAlg n a) v = conj (Frame.realize 1 a v) := by
  refine type_induction (fun t => Frame.realize 1 t (fun j => c • v j) =
    c • Frame.realize 1 t v ∧ Frame.realize 1 (barAlg n t) v = conj (Frame.realize 1 t v))
    ?_ ?_ ?_ ?_ ha
  · intro J K
    rw [blade,← monomial_basis,monomial,word_zero .anti,mul_one,word,
      ιMulti_succ_apply,ιMulti_zero_apply,mul_one,barAlg_ι]
    rw [letter_value,letter_value,letter_value,Function.comp_apply,exchange_hol,Frame.hol,Frame.hol,Frame.anti,dotProduct_smul]
    simp [dotProduct]
  · simp
  · intro a b h k
    simp only [map_add,ContinuousAlternatingMap.add_apply,smul_add,h.1,k.1,h.2,k.2,and_self]
  · intro z a h
    simp only [barAlg_smul,map_smul,ContinuousAlternatingMap.smul_apply,h.1,h.2,smul_eq_mul,map_mul]
    exact ⟨mul_left_comm _ _ _,trivial⟩

open ScalarSection HolBundle.Presentation
variable {q : ℕ} {b : A.Pure (q+1)} (v : HolOne b) (p : Y)
    {x : H (q+1)} (hx : x ∈ (b.coord p).target)

def holCoord (b : A.Pure (q+1)) (v : HolOne b) (p : Y) : H (q+1) → Step2Flat.Form (H (q+1)) 1 :=
  letI := b.charted
  coordinate (b.coord p) (realize b (cycle b v).val)

include hx in
theorem holCoord_value (w : Fin 1 → H (q+1)) (c : ℂ) :
    letI := b.charted
    holCoord b v p x (fun j => c • w j) = c • holCoord b v p x w ∧
    coordinate (b.coord p) (mixed b v) x w =
      conj (holCoord b v p x w) - holCoord b v p x w := by
  let := b.charted
  let a := display b p
  let z := (b.coord p).symm x
  have hz : z ∈ a.val.base := (b.coord p).map_target hx
  have h₁ := at_point b (cycle b v).val p ((b.coord p).map_target hx)
  have h₂ := at_point b (antiForm b v) p ((b.coord p).map_target hx)
  rw [(b.coord p).right_inv hx] at h₁ h₂
  have hc := conjugate_read (cycle b v).val a.val hz (by trivial)
  have ha : Presentation.Form.point (antiForm b v) a.val z 0 =
      barAlg a.val.dim (Presentation.Form.point (cycle b v).val a.val z 0) := hc
  have ht := Presentation.Form.point_degree (cycle b v).val a.val hz (by trivial) 0
  have he := hol_type_value ht w c
  change coordinate (b.coord p) _ x _ = _ ∧
    coordinate (b.coord p) (realize b (antiForm b v)) x w - holCoord b v p x w = _
  unfold holCoord
  rw [h₁,h₂,ha]
  exact ⟨he.1,congrArg (fun t : ℂ => t - Frame.realize 1
    (Presentation.Form.point (cycle b v).val a.val z 0) w) he.2⟩

variable [T2Space Y] [CompactSpace Y] (g : Fundamental.Metric b) (hg : g.Kahler)

include hg hx in
theorem holCoord_closed : extDeriv (holCoord b v p) x = 0 := by
  let := b.charted
  let a := display b p
  let T := IsUnitaryFlat.trivial A 1
  have he : IsUnitaryFlat.adapted a.val () = a.val := by
    unfold IsUnitaryFlat.adapted
    congr 1
    exact inf_eq_left.mpr le_top
  have hm := T.identity_matrix a.val ()
  rw [he] at hm
  have hd := Hodge.DeRham.D_column T.metric (a := a) hm
    ((Forms A).asMixed ⊤ 1 0 (cycle b v).val) 0
  rw [(KahlerClosed.one_form g hg (cycle b v)).1] at hd
  have hz : Bidegree.d (Bidegree.direction a.val.domain) ((cycle b v).val.val a 0) = 0 := hd.symm
  have heq := LocalBranch.germ (branch b (cycle b v).val) (agrees b (cycle b v).val) p hx
  refine heq.extDeriv_eq.trans ?_
  change extDeriv (pullLocal id 1 ((cycle b v).val.val a 0)) x = 0
  rw [pullLocal_d _ _ contDiffAt_id
    (show x ∈ a.val.domain from ⟨hx,(b.coord p).map_target hx⟩),hz]
  ext w
  rw [pullLocal,FormPullback.pullback,map_zero,map_zero]
  rfl

end
end KT3.KahlerOne
#print axioms KT3.KahlerOne.hol_type_value
#print axioms KT3.KahlerOne.holCoord_value
#print axioms KT3.KahlerOne.holCoord_closed