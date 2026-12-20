import TransverseFormula

/-! # From the action on a holomorphic generator to the smooth trace at a point -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection TopSlot ComplexTangent Positivity
open KT3.CanonicalDual KT3.StructureDual KT3.SerreRestriction KT3.SerreTube
open KT3.ResidueStalks.Global (residue)
open KT3.DolbeaultExt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.LaurentFamily.Transverse
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (a : (dualPresentation (idealBundle hi bx by')).Display)
    (d : (dualPresentation (line A)).Display) {y : Y}

def generatorImage :=
  encodeTwist by' (iso A) (pre i.val.base a.base)
    ((residue hi bx by').val.app (op a.base) (generator bx (idealIso hi bx by') a))

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y] in
theorem eval_dz {m : ℕ} {U : Opens (ComplexTangent.H m)} {z : ComplexTangent.H m} (hz : z ∈ U) :
    Bidegree.evaluate U z (TopSlot.dz U) = monomial (fullIndex m) (emptyIndex m) := by
  rw [TopSlot.dz,evaluate_basic,show (1 : Scalar U).val z = 1 from one_value hz,one_smul]

omit [ConnectedSpace Y] in
theorem factor (v : PoleForm hi bx by') (h : i.val.base y ∈ a.base) :
    ∃ β : Local a.domain, β ∈ degree a.domain 0 q ∧
      v.val ⟨a,le_top⟩ 0 = dz a.domain * β := by
  let w := v.val ⟨a,le_top⟩ 0
  have hw : w ∈ degree a.domain a.dim q := by
    have hd : q+1+1 = a.dim := (bx _).symm.trans (Atlas.dim_eq a.admitted (a.source h))
    exact (congrArg (fun p => w ∈ degree a.domain p q) hd).mp (Form.degree v a le_top 0)
  exact ⟨_,strip_type w,(join_strip hw).symm⟩

theorem smooth_point (v : PoleForm hi bx by')
    (ha : i.val.base y ∈ a.base) (hd : y ∈ d.base) :
    ∃ β : Bidegree.Alg a.dim,
    Form.point v a (i.val.base y) 0 = monomial (fullIndex a.dim) (emptyIndex a.dim) * β ∧
    Form.point (trace hi v) d y 0 = Form.point (generatorImage hi a) d y 0 *
      back (Jacobian.hol (Display.along i.val.base d a) (d.e y)) β := by
  obtain ⟨β,hβ,hv⟩ := factor hi a v ha
  let W := pre i.val.base a.base
  let d' := d.cut W
  have hy : y ∈ d'.base := ⟨hd,ha⟩
  refine ⟨Bidegree.evaluate a.domain (a.e (i.val.base y)) β,?_,?_⟩
  · rw [Form.point_eq _ a le_top ha,Display.atPoint,hv,wedge_eval,eval_dz (a.to_domain ha)]
  · have he := trace_wedge hi v a d' (d.cut_in W)
      (generator bx (idealIso hi bx by') a) β hβ (by rw [generator_column]; exact hv)
    have hya : y ∈ W := ha
    rw [← Form.point_cut _ d W hd hya (show y ∈ (⊤ : Opens Y) from trivial),
      ← Form.point_cut (generatorImage hi a) d W hd hya hya,
      Form.point_eq _ d' le_top hy,Form.point_eq _ d' (d.cut_in W) hy,Display.atPoint,
      Display.atPoint,he,wedge_eval,DolbeaultExt.pull_apply,
      Substitution.pullForm_apply _ _ (d'.to_domain hy),
      Display.along_value d' a i.val.base hy]
    rfl

end
end KT3.LaurentFamily.Transverse
#print axioms KT3.LaurentFamily.Transverse.factor
#print axioms KT3.LaurentFamily.Transverse.smooth_point
