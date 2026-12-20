module

public import NormalLocalPlane

/-! # Dual coordinates in a normal orthonormal frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] 
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "JY" => 𝓘(ℝ,F)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)


namespace LocalPlane


variable {g} {y : Y} {u v : TangentSpace 𝓘(ℝ,E) (i y)}

/-- The complex coordinate of a vector against the chosen normal axes. -/
def coord (g : NativeMetric E M) (x : M) (a b w : TangentSpace JM x) : ℂ :=
  (g.inner x a w : ℂ) + (g.inner x b w : ℂ) * Complex.I

theorem coord_span (h : IsPair g F i y u v) (z : ℂ) :
    coord g (i y) u v (span h z).val = z := by
  change coord g (i y) u v (z.re • u + z.im • v) = z
  obtain ⟨_,_,hu,hv,huv⟩ := h
  have hvu := (g.symm (i y) v u).trans huv
  simp [coord,hu,hv,huv,hvu,smul_eq_mul,Complex.re_add_im]

private theorem span_norm (h : IsPair g F i y u v) (z : ℂ) :
    Real.sqrt (g.inner (i y) (span h z).val (span h z).val) = ‖z‖ := by
  change Real.sqrt (g.inner (i y) (z.re • u + z.im • v) (z.re • u + z.im • v)) = ‖z‖
  obtain ⟨_,_,hu,hv,huv⟩ := h
  have hvu := (g.symm (i y) v u).trans huv
  rw [← Real.sqrt_sq (norm_nonneg z),Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply,hu,hv,huv,hvu,smul_eq_mul]

/-- Use the prescribed frame where it is orthonormal, an arbitrary isometry elsewhere. -/
theorem adapted_plane (g : NativeMetric E M) (y : Y) (a b : TangentSpace JM (i y))
    (hd : Module.finrank ℝ (perpendicular g F i y) = 2) [FiniteDimensional ℝ E] :
    ∃ e : ℂ ≃ₗ[ℝ] ↥(perpendicular g F i y),
      (∀ z, Real.sqrt (g.inner (i y) (e z).val (e z).val) = ‖z‖) ∧
      ∀ h : IsPair g F i y a b, (∀ z, e z = span h z) ∧
        ∀ w, e.symm w = coord g (i y) a b w.val := by
  by_cases h : IsPair g F i y a b
  · have hin : Injective (span h) := by
      intro t s he
      rw [← coord_span h t,← coord_span h s,he]
    have hh := Complex.finrank_real_complex.trans hd.symm
    have hb : Bijective (span h) :=
      ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh).mp hin⟩
    let e := LinearEquiv.ofBijective _ hb
    refine ⟨e,span_norm h,fun _ => ⟨fun _ => rfl,?_⟩⟩
    intro w
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [e.symm_apply_apply]
    exact (coord_span h z).symm
  · obtain ⟨e,he⟩ := metric_plane (normalCore g F i y) hd
    exact ⟨e,he,fun hh => (h hh).elim⟩

variable {D Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Z] [ChartedSpace D Z] {x : Z}
local notation "JZ" => 𝓘(ℝ,D)
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JC" => 𝓘(ℝ,ℂ)
local notation "JD" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)

theorem field_inner (g : NativeMetric E M) {a : Z → M}
    {s t : ∀ q, TangentSpace JM (a q)}
    (hs : ContMDiffAt JZ JT ∞ (fun q => (⟨a q,s q⟩ : TM)) x)
    (ht : ContMDiffAt JZ JT ∞ (fun q => (⟨a q,t q⟩ : TM)) x) :
    ContMDiffAt JZ JR ∞ (fun q => g.inner (a q) (s q) (t q)) x := by
  have hb : ContMDiffAt JZ JM ∞ a x := (Bundle.contMDiffAt_totalSpace_iff.mp hs).1
  have h : ContMDiffAt JZ (ModelWithCorners.prod JM JR) ∞
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (a q)
        (g.inner (a q) (s q) (t q))) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ)
      (E₁ := TangentSpace JM) (E₂ := TangentSpace JM)
      (b := a) (ψ := fun q => g.inner (a q)) (v := s) (w := t)
    · exact g.contMDiff.contMDiffAt.comp x hb
    · exact hs
    · exact ht
  exact (Bundle.contMDiffAt_totalSpace_iff.mp h).2

theorem smooth_coord (g : NativeMetric E M) {a : Z → M}
    {s t w : ∀ q, TangentSpace JM (a q)}
    (hs : ContMDiffAt JZ JT ∞ (fun q => (⟨a q,s q⟩ : TM)) x)
    (ht : ContMDiffAt JZ JT ∞ (fun q => (⟨a q,t q⟩ : TM)) x)
    (hw : ContMDiffAt JZ JT ∞ (fun q => (⟨a q,w q⟩ : TM)) x) :
    ContMDiffAt JZ JC ∞ (fun q => coord g (a q) (s q) (t q) (w q)) x := by
  have h : ContMDiff JR JC ∞ Complex.ofReal := Complex.ofRealCLM.contDiff.contMDiff
  have hI : ContMDiff JR JC ∞ (fun r : ℝ => (r : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff
  exact (h.contMDiffAt.comp x (field_inner g hs hw)).add
    (hI.contMDiffAt.comp x (field_inner g ht hw))

theorem smooth_read (g : NativeMetric E M) (u v : (y : Y) → TangentSpace JM (i y))
    (d : Z → normalSet g F i) (hd : SmoothPair (A:=D) F (fun q => (d q).val) x)
    (hu : ContMDiffAt JY JT ∞ (fun t => (⟨i t,u t⟩ : TM)) (d x).val.1)
    (hv : ContMDiffAt JY JT ∞ (fun t => (⟨i t,v t⟩ : TM)) (d x).val.1) :
    ContMDiffAt JZ JD ∞ (fun q => ((d q).val.1,coord g (i (d q).val.1)
      (u (d q).val.1) (v (d q).val.1) (d q).val.2.snd)) x := by
  let b := fun q => (d q).val.1
  let a := fun q => i (b q)
  have hw : ContMDiffAt JZ JT ∞ (fun q => (⟨a q,(d q).val.2.snd⟩ : TM)) x := by
    apply hd.2.congr_of_eventuallyEq
    exact Eventually.of_forall fun q =>
      congrArg (fun m : M => (⟨m,(d q).val.2.snd⟩ : TM)) (d q).property.1.symm
  exact hd.1.prodMk (smooth_coord g (a:=a) (s:=fun q => u (b q)) (t:=fun q => v (b q))
    (hu.comp x hd.1) (hv.comp x hd.1) hw)

end LocalPlane
end ANNS.NormalTube
#print axioms ANNS.NormalTube.LocalPlane.adapted_plane
#print axioms ANNS.NormalTube.LocalPlane.smooth_read