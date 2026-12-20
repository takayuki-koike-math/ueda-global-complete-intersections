module

public import NormalLocalPair

/-! # Local smooth length-preserving coordinates for the normal bundle -/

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
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "JY" => 𝓘(ℝ,F)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)


namespace LocalPlane

def IsPair (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (y : Y) (u v : TangentSpace 𝓘(ℝ,E) (i y)) : Prop :=
  u ∈ perpendicular g F i y ∧ v ∈ perpendicular g F i y ∧
  g.inner (i y) u u = 1 ∧ g.inner (i y) v v = 1 ∧ g.inner (i y) u v = 0

variable {g} {y : Y} {u v : TangentSpace 𝓘(ℝ,E) (i y)}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ Y] in
private theorem span_length (h : IsPair g F i y u v) (z : ℂ) :
    Real.sqrt (g.inner (i y) (z.re • u + z.im • v) (z.re • u + z.im • v)) = ‖z‖ := by
  obtain ⟨_,_,hu,hv,huv⟩ := h
  have hvu := (g.symm (i y) v u).trans huv
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hu,hv,huv,hvu]
  rw [← Real.sqrt_sq (norm_nonneg z),Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply]

def span (h : IsPair g F i y u v) : ℂ →ₗ[ℝ] ↥(perpendicular g F i y) where
  toFun z := ⟨z.re • u + z.im • v,add_mem (Submodule.smul_mem _ _ h.1) (Submodule.smul_mem _ _ h.2.1)⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Complex.add_re,Complex.add_im,Submodule.coe_add,add_smul]
    abel
  map_smul' r x := by
    apply Subtype.ext
    simp [smul_add,mul_smul]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ Y] in
private theorem span_injective (h : IsPair g F i y u v) : Injective (span h) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hh : Real.sqrt (g.inner (i y) (span h z).val (span h z).val) = ‖z‖ := span_length h z
  rw [hz] at hh
  simpa using hh.symm

variable (g) (y : Y) (u v : TangentSpace 𝓘(ℝ,E) (i y))

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] in
include hi in
private theorem choose_linear (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) :
    ∃ e : ℂ ≃ₗ[ℝ] ↥(perpendicular g F i y),
      (∀ z, Real.sqrt (g.inner (i y) (e z).val (e z).val) = ‖z‖) ∧
      (IsPair g F i y u v → ∀ z : ℂ, (e z).val = z.re • u + z.im • v) := by
  have hd := finrank_perpendicular g hi hdim y
  by_cases h : IsPair g F i y u v
  · have he : Module.finrank ℝ ℂ = Module.finrank ℝ (perpendicular g F i y) :=
      Complex.finrank_real_complex.trans hd.symm
    have hb : Bijective (span h) :=
      ⟨span_injective h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (span_injective h)⟩
    exact ⟨LinearEquiv.ofBijective _ hb,span_length h,fun _ _ => rfl⟩
  · obtain ⟨e,he⟩ := metric_plane (normalCore g F i y) hd
    exact ⟨e,he,fun hh => (h hh).elim⟩

local notation "JC" => 𝓘(ℝ,ℂ)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ Y] in
private theorem span_smooth (u v : (y : Y) → TangentSpace 𝓘(ℝ,E) (i y))
    (hu : ContMDiffAt JY JT ∞ (fun t => (⟨i t,u t⟩ : TM)) y)
    (hv : ContMDiffAt JY JT ∞ (fun t => (⟨i t,v t⟩ : TM)) y)
    (z : ℂ) :
    ContMDiffAt (ModelWithCorners.prod JY JC) JT ∞
      (fun q : Y × ℂ => (⟨i q.1,q.2.re • u q.1 + q.2.im • v q.1⟩ : TM)) (y,z) := by
  have hf : ContMDiffAt (ModelWithCorners.prod JY JC) JY ∞ Prod.fst (y,z) := contMDiffAt_fst
  have hs : ContMDiffAt (ModelWithCorners.prod JY JC) JC ∞ Prod.snd (y,z) := contMDiffAt_snd
  have hr : ContMDiffAt (ModelWithCorners.prod JY JC) 𝓘(ℝ,ℝ) ∞ (fun q : Y × ℂ => q.2.re) (y,z) :=
    (Complex.reCLM.contDiff.contDiffAt.contMDiffAt).comp (y,z) hs
  have hi' : ContMDiffAt (ModelWithCorners.prod JY JC) 𝓘(ℝ,ℝ) ∞ (fun q : Y × ℂ => q.2.im) (y,z) :=
    (Complex.imCLM.contDiff.contDiffAt.contMDiffAt).comp (y,z) hs
  obtain ⟨hb,h₁⟩ := Bundle.contMDiffAt_totalSpace_iff.mp (hu.comp (y,z) hf)
  have h₂ := (Bundle.contMDiffAt_totalSpace_iff.mp (hv.comp (y,z) hf)).2
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨hb,?_⟩
  simp only [Function.comp_apply,TangentBundle.trivializationAt_apply,map_smul,map_add] at h₁ h₂ ⊢
  exact (hr.smul h₁).add (hi'.smul h₂)

end LocalPlane

open LocalPlane

/-- A fibrewise isometry, smooth on all fibres over a neighbourhood of p.
Outside that neighbourhood no regularity in the base variable is required. -/
theorem exists_local_plane (hi : Manifold.IsSmoothEmbedding JY JM ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ e : (Y × ℂ) ≃ normalSet g F i,
      (∀ q, (e q).val.1 = q.1) ∧ (∀ q, normalLength g (e q) = ‖q.2‖) ∧
      ∀ᶠ y in 𝓝 p, ∀ z : ℂ, ContinuousAt e (y,z) ∧
        ContMDiffAt (ModelWithCorners.prod JY 𝓘(ℝ,ℂ)) JT ∞ (fun q => (e q).val.2) (y,z) := by
  obtain ⟨u,v,h⟩ := exists_local_pair g hi hdim p
  choose L hL hspan using fun y => choose_linear g hi y (u y) (v y) hdim
  let e := planeEquiv g L
  refine ⟨e,fun _ => rfl,fun q => hL q.1 q.2,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  intro z
  have ht : ContMDiffAt (ModelWithCorners.prod JY 𝓘(ℝ,ℂ)) JT ∞ (fun q => (e q).val.2) (y,z) := by
    have hh := hy.self_of_nhds
    apply (span_smooth y u v hh.1 hh.2.1 z).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (y,z)).eventually hy] with q hq
    exact congrArg (fun w : TangentSpace JM (i q.1) => (⟨i q.1,w⟩ : TM))
      (hspan q.1 hq.2.2 q.2)
  have hc : ContinuousAt (fun q => (e q).val) (y,z) := continuousAt_fst.prodMk ht.continuousAt
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr hc,ht⟩

end ANNS.NormalTube
#print axioms ANNS.NormalTube.exists_local_plane