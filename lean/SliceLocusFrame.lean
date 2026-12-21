import SliceLocusRank
import CINormalized

/-! # Independence of the rank test from ambient charts and line frames -/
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

theorem derivative_scale_zero (bx : AX.Pure N) {f : X → ℂ} {g l : X → H r}
    (hf : AX.Good f x) (hg : AX.Good g x) (hz : g x = 0) (he : l =ᶠ[𝓝 x] f • g) :
    fderiv ℂ (l ∘ (bx.coord x).symm) (bx.coord x x) =
      f x • fderiv ℂ (g ∘ (bx.coord x).symm) (bx.coord x x) := by
  let c := bx.coord x
  have hx : x ∈ c.source := bx.mem x
  have hf' : AnalyticAt ℂ (f ∘ c.symm) (c x) :=
    (Atlas.good_iff (bx.admitted x) hx).mp hf
  have hg' : AnalyticAt ℂ (g ∘ c.symm) (c x) :=
    (Atlas.good_iff (bx.admitted x) hx).mp hg
  have he' : (l ∘ c.symm) =ᶠ[𝓝 (c x)] ((f ∘ c.symm) • (g ∘ c.symm)) :=
    (c.tendsto_symm hx).eventually he
  have hd := hf'.differentiableAt.hasFDerivAt.smul hg'.differentiableAt.hasFDerivAt
  change fderiv ℂ (l ∘ c.symm) (c x) = _
  rw [he'.fderiv_eq,hd.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  change f (c.symm (c x)) • fderiv ℂ (g ∘ c.symm) (c x) w +
    fderiv ℂ (f ∘ c.symm) (c x) w • g (c.symm (c x)) = _
  rw [c.left_inv hx,hz,smul_zero,add_zero]
  rfl

theorem surj_of_scale {D : H N →L[ℂ] H r} {c : ℂ} (hn : c ≠ 0)
    (hd : Function.Surjective D) : Function.Surjective (c • D) := by
  intro y
  obtain ⟨z,hz⟩ := hd (c⁻¹ • y)
  exact ⟨z,by rw [smul_apply,hz,smul_inv_smul₀ hn]⟩

theorem constraints_surj (bx : AX.Pure N) (s : Fin (r+1) → Frame.sec M ⊤)
    (v : H r) (a : Frame M U) (b : Frame M V) (ha : x ∈ U) (hb : x ∈ V)
    (hl : x ∈ locus s v) {c : OpenPartialHomeomorph X (H n)}
    (hc : AX.Admits ⟨n,c⟩) (hx : x ∈ c.source)
    (hd : Function.Surjective (fderiv ℂ (constraints s v b ∘ c.symm) (c x))) :
    Function.Surjective (fderiv ℂ (constraints s v a ∘ (bx.coord x).symm) (bx.coord x x)) := by
  have hr : AX.Good (ratio a b) x :=
    Atlas.extend_good (A := AX) (W := U ⊓ V) _ ⟨ha,hb⟩
  have he : constraints s v a =ᶠ[𝓝 x] ratio a b • constraints s v b := by
    filter_upwards [U.isOpen.eventually_mem ha,V.isOpen.eventually_mem hb] with y hy hz
    exact constraints_change s v a b hy hz
  have hg := constraints_good s v b hb
  rw [derivative_scale_zero bx hr hg ((mem_locus_iff s v b hb).mp hl) he]
  apply surj_of_scale (ratio_ne a b ha hb)
  rw [chart_derivative hc (bx.admitted x) hx (bx.mem x) hg] at hd
  intro y
  obtain ⟨z,hz⟩ := hd y
  exact ⟨_,hz⟩

end KT3.CI
end
#print axioms KT3.CI.derivative_scale_zero
#print axioms KT3.CI.surj_of_scale
#print axioms KT3.CI.constraints_surj
