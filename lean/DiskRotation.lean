import DiskPanel
import NormalPlane
import AngularRotation

/-! # Reframing a single normal plane at every base point

A change of frame multiplies a complex coordinate by a unit of modulus one.
The induced angular shift is measurable whenever the unit is. No continuity
of the chosen reference frame is used here. -/
namespace ANNS.NormalTube.AngularFrame
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary ANNS.ChapterIII.ComplexTangent
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E]

theorem nonempty (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) :
    Nonempty (AngularFrame g F i) := by
  obtain ⟨e,hb,hl⟩ := exists_plane g hi hdim
  exact ⟨⟨e,hb,hl⟩⟩

variable (V : AngularFrame g F i) (u : Y → ℂ) (hu : ∀ y, ‖u y‖ = 1)

private theorem unit_ne {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)

def spin : AngularFrame g F i where
  e :=
    { toFun := fun p => V.e (p.1,p.2 / u p.1)
      invFun := fun w => ((V.e.symm w).1,(V.e.symm w).2 * u (V.e.symm w).1)
      left_inv := fun p => by
        dsimp only
        rw [V.e.symm_apply_apply]
        exact Prod.ext rfl (div_mul_cancel₀ _ (unit_ne (hu p.1)))
      right_inv := fun w => by
        dsimp only
        rw [mul_div_cancel_right₀ _ (unit_ne (hu _)),Prod.mk.eta,V.e.apply_symm_apply] }
  base p := V.base _
  length p := (V.length (p.1,p.2 / u p.1)).trans
    (by rw [norm_div,hu,div_one])

def argument (y : Y) : ℝ := (u y).arg

theorem spin_circle (t : ℝ) (p : Y × ℝ) :
    (V.spin u hu).circle t (FiberRotation.rotate (argument u) p) = V.circle t p := by
  change onNormal g F i (V.e (p.1,t • KT3.Normal.dir
    (FiberRotation.rotate (argument u) p).2 / u p.1)) = _
  unfold argument
  rw [KT3.Normal.dir_rotate (g := u) p (hu p.1),
    Complex.real_smul,← mul_assoc,mul_div_cancel_right₀ _ (unit_ne (hu _)),← Complex.real_smul]
  rfl

theorem circle_spin (t : ℝ) (p : Y × ℝ) :
    (V.spin u hu).circle t p = V.circle t (FiberRotation.rotate (-argument u) p) := by
  have he : KT3.Normal.dir (-argument u p.1) = (u p.1)⁻¹ := by
    have hh := KT3.Normal.dir_arg (hu p.1)
    rw [argument,KT3.Normal.dir,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    exact congrArg Inv.inv hh
  change onNormal g F i (V.e (p.1,t • KT3.Normal.dir p.2 / u p.1)) =
    onNormal g F i (V.e (p.1,t • KT3.Normal.dir
      (FiberRotation.shift (-argument u p.1) p.2)))
  rw [KT3.Normal.dir_shift,he,div_eq_mul_inv,Complex.real_smul,Complex.real_smul,mul_assoc]

end
end ANNS.NormalTube.AngularFrame

#print axioms ANNS.NormalTube.AngularFrame.nonempty
#print axioms ANNS.NormalTube.AngularFrame.spin_circle
#print axioms ANNS.NormalTube.AngularFrame.circle_spin
