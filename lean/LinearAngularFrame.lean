import DiskOriented
import PlaneRotation

/-! # Fibrewise real-linear normal frames -/

namespace ANNS.NormalTube
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 770000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M}


open ANNS.BoxFormStokes
namespace AngularFrame

/-- Keep the real-linear identifications of the normal planes, including outside
the base chart where we impose no continuity requirement. -/
def IsLinear (V : AngularFrame g F i) : Prop :=
  ∃ L : ∀ y, ℂ ≃ₗ[ℝ] ↥(perpendicular g F i y), V.e = planeEquiv g L

variable {V W : AngularFrame g F i}

theorem IsLinear.transition (hV : V.IsLinear) (hW : W.IsLinear) (y : Y) :
    ∃ D : ℂ →L[ℝ] ℂ, (∀ z, W.e (y,z) = V.e (y,D z)) ∧ ∀ z, ‖D z‖ = ‖z‖ := by
  obtain ⟨A,hA⟩ := hV
  obtain ⟨B,hB⟩ := hW
  let D := ((B y).trans (A y).symm).toContinuousLinearEquiv.toContinuousLinearMap
  have he (z : ℂ) : W.e (y,z) = V.e (y,D z) := by
    rw [hA,hB]
    apply Subtype.ext
    exact congrArg (fun u : ↥(perpendicular g F i y) =>
      (y,(⟨i y,u.val⟩ : TangentBundle 𝓘(ℝ,E) M))) ((A y).apply_symm_apply (B y z)).symm
  exact ⟨D,he,fun z => (V.length (y,D z)).symm.trans
    ((congrArg (normalLength g) (he z).symm).trans (W.length (y,z)))⟩

open ANNS.ChapterIII.ComplexTangent
section
variable {d : ℕ} {Z : Type} [TopologicalSpace Z] [ChartedSpace (H d) Z]
    {j : Z → M} {U : AngularFrame g (H d) j}

theorem IsLinear.orient (h : U.IsLinear) (s : Bool) : (U.orient s).IsLinear := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun y => (Polar.normal s).toLinearEquiv.trans (A y),?_⟩
  apply Equiv.ext
  intro w
  change U.e (w.1,Polar.normal s w.2) = _
  rw [hA]
  rfl

end
end AngularFrame
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.IsLinear.transition
#print axioms ANNS.NormalTube.AngularFrame.IsLinear.orient
