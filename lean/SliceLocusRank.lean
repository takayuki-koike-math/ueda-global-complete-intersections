import SliceLocusBranch

/-! # Normal rank of directional slices along the base -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

/-- Quotient by the normal line spanned by `(1,v)`. -/
def sliceProjection (v : H r) : H (r+1) →L[ℂ] H r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w j => w j.succ - v j * w 0
    map_add' := by
      intro w t
      funext j
      simp only [Pi.add_apply]
      ring
    map_smul' := by
      intro c w
      funext j
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

theorem sliceProjection_surjective (v : H r) : Function.Surjective (sliceProjection v) := by
  intro y
  refine ⟨Fin.cons 0 y,?_⟩
  funext j
  change (Fin.cons (α := fun _ => ℂ) 0 y) j.succ - v j * (Fin.cons (α := fun _ => ℂ) 0 y) 0 = y j
  simp

variable (s : Fin (r+1) → Frame.sec M ⊤) (v : H r) (a : Frame M U) (b : Frame M V)

theorem constraints_change (ha : x ∈ U) (hb : x ∈ V) :
    constraints s v a x = ratio a b x • constraints s v b x := by
  change sliceProjection v (components s a x) = ratio a b x • sliceProjection v (components s b x)
  rw [components_change s a b ha hb,map_smul]

theorem constraints_deriv (bx : AX.Pure N) (ha : x ∈ U) :
    fderiv ℂ (constraints s v a ∘ (bx.coord x).symm) (bx.coord x x) =
      (sliceProjection v).comp (fderiv ℂ (components s a ∘ (bx.coord x).symm) (bx.coord x x)) := by
  have hd : AnalyticAt ℂ (components s a ∘ (bx.coord x).symm) (bx.coord x x) :=
    (Atlas.good_iff (bx.admitted x) (bx.mem x)).mp (components_good s a ha)
  exact ((sliceProjection v).hasFDerivAt.comp _ hd.differentiableAt.hasFDerivAt).fderiv

variable {i : A.object ⟶ AX.object} {bx : AX.Pure (n+(r+1))} {s}

theorem IsTransverse.slice_surjective (h : IsTransverse i bx s) (v : H r) (p : Y)
    (a : Frame M U) (ha : i.val.base p ∈ U) :
    Function.Surjective (fderiv ℂ (constraints s v a ∘ (bx.coord (i.val.base p)).symm)
      (bx.coord (i.val.base p) (i.val.base p))) := by
  rw [constraints_deriv s v a bx ha]
  exact (sliceProjection_surjective v).comp (h.at_frame p a ha).2

end KT3.CI
end
#print axioms KT3.CI.sliceProjection_surjective
#print axioms KT3.CI.constraints_change
#print axioms KT3.CI.constraints_deriv
#print axioms KT3.CI.IsTransverse.slice_surjective
