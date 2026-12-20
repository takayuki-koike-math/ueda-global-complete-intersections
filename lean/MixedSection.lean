import ScalarSection
import PatchContraction

/-! # The smooth real-linear family of one-forms given by conjugation minus identity -/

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

variable {Y : TopCat.{0}} {A : Atlas Y} {q : ℕ} (b : A.Pure (q+1))

open ScalarSection
open scoped ComplexConjugate

private theorem cast_smul {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] (c : ℝ) (v : V) : (c : ℂ) • v = c • v := by
  simpa only [Complex.real_smul,mul_one,one_smul] using smul_assoc c (1:ℂ) v

def mixed : letI := b.charted
    HolOne b →ₗ[ℝ] Section (E := H (q+1)) (M := Y) 1 := by
  let := b.charted
  let L := ScalarSection.linear (p := 0) (r := 1) b
  let R := ScalarSection.linear (p := 1) (r := 0) b
  refine {
    toFun := fun v => L (antiForm b v) - R (cycle b v).val
    map_add' := ?_
    map_smul' := ?_ }
  · intro v w
    have h : (cycle b (v+w)).val = (cycle b v).val + (cycle b w).val := by
      rw [cycle,map_add,map_add]
      rfl
    rw [antiForm,antiForm,antiForm,h,Presentation.Partners.metricDual_add,map_add,map_add]
    abel
  · intro c v
    have h : (cycle b (c • v)).val = (c : ℂ) • (cycle b v).val := by
      rw [← cast_smul c v,cycle,map_smul,map_smul]
      rfl
    rw [antiForm,antiForm,h,Presentation.Partners.metricDual_smul,Complex.conj_ofReal,
      map_smul,map_smul,RingHom.id_apply,smul_sub]
    funext y
    apply ContinuousAlternatingMap.ext
    intro w
    simp only [Pi.sub_apply,Pi.smul_apply,ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul,Complex.real_smul]

theorem mixed_smooth (v : HolOne b) (t : Y) :
    letI := b.charted
    ContDiffOn ℝ ∞ (coordinate (b.coord t) (mixed b v)) (b.coord t).target := by
  let := b.charted
  exact (smooth b (antiForm b v) t).sub (smooth b (cycle b v).val t)

section
variable {b} (gy : Fundamental.Metric b)

def mixedSpace [CompactSpace Y] [T2Space Y] : letI := b.charted
    Space gy →ₗ[ℝ] Section (E := H (q+1)) (M := Y) 1 := by
  let := b.charted
  exact (mixed b).comp ((holomorphic gy).toLinearMap.restrictScalars ℝ)

theorem mixedSpace_smooth [CompactSpace Y] [T2Space Y] (v : Space gy) (t : Y) :
    letI := b.charted
    ContDiffOn ℝ ∞ (coordinate (b.coord t) (mixedSpace gy v)) (b.coord t).target :=
  mixed_smooth b (holomorphic gy v) t

end

variable (v : HolOne b) (t : Y)

theorem mixed_at {y : Y} (hy : y ∈ (b.coord t).source) :
    letI := b.charted
    let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
    let D : DisplayRead (line A) (H (q+1)) y := ⟨display b t,hy,M⟩
    coordinate (b.coord t) (mixed b v) (b.coord t y) = D.anti (antiForm b v) - D.hol v := by
  let := b.charted
  intro M D
  exact congrArg₂ (· - ·) (at_point b (antiForm b v) t hy) (at_point b (cycle b v).val t hy)

variable {X : TopCat.{0}} {AX : Atlas X} {bx : AX.Pure (q+1+1)}
    {i : A.object ⟶ AX.object} (Q : ResidueStalks.Patch i bx b) {y : Y} (hy : i.val.base y ∈ Q.U)

include hy in
theorem point_patch {p r : ℕ} (w : (Forms A).Form ⊤ p r) :
    Presentation.Form.point w (display b Q.p).val y 0 =
      Presentation.Form.point w Q.alongScalar y 0 := by
  have hm : y ∈ (display b Q.p).val.base := Q.domain hy
  have h := DolbeaultPull.read_change w (display b Q.p).val Q.alongScalar hm hy (by trivial)
  have h' := DolbeaultPull.read_change w Q.alongScalar Q.alongScalar hy hy (by trivial)
  exact h.trans h'.symm

/-- In the residue chart, use exactly the scalar frame chosen for the
holomorphic and antiholomorphic factors of the inner boundary. -/
theorem mixed_patch :
    letI := b.charted
    let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
    let D := (Q.D hy M).scalarFrame
    coordinate (b.coord Q.p) (mixed b v) (b.coord Q.p y) =
      D.anti (antiForm b v) - D.hol v := by
  let := b.charted
  intro M D
  have h (p r : ℕ) (w : (Forms A).Form ⊤ p r) :=
    (at_point b w Q.p (Q.domain hy)).trans
      (congrArg (Bidegree.Frame.realize 1) (point_patch b Q hy w))
  exact congrArg₂ (· - ·) (h 0 1 (antiForm b v)) (h 1 0 (cycle b v).val)

end
end KT3.KahlerOne

#print axioms KT3.KahlerOne.mixed
#print axioms KT3.KahlerOne.mixedSpace
#print axioms KT3.KahlerOne.mixed_smooth
#print axioms KT3.KahlerOne.mixedSpace_smooth
#print axioms KT3.KahlerOne.mixed_at
#print axioms KT3.KahlerOne.mixed_patch