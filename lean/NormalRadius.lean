module

public import ANNS.ChapterI.TubularNeighborhood
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The norm of the normal coordinate of a tubular neighbourhood -/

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
variable [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (g : NativeMetric E M) {i : Y → M}

def squaredLength (v : TM) : ℝ := g.inner v.proj v.snd v.snd

omit [FiniteDimensional ℝ E] in
theorem squaredLength_smooth : ContMDiff JT JR ∞ (squaredLength g) := by
  intro x
  have hb : ContMDiffAt JT JM ∞ (fun m : TM => m.proj) x :=
    (Bundle.contMDiffAt_totalSpace_iff.mp
      (contMDiffAt_id : ContMDiffAt JT JT ∞ (id : TM → TM) x)).1
  have hs : ContMDiffAt JT (ModelWithCorners.prod JM JR) ∞
      (fun m : TM => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) m.proj
        (g.inner m.proj m.snd m.snd)) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ)
      (E₁ := TangentSpace JM) (E₂ := TangentSpace JM)
      (b := fun m : TM => m.proj) (ψ := fun m : TM => g.inner m.proj)
      (v := fun m : TM => m.snd) (w := fun m : TM => m.snd)
    · exact g.contMDiff.contMDiffAt.comp x hb
    · exact contMDiffAt_id
    · exact contMDiffAt_id
  exact (Bundle.contMDiffAt_totalSpace_iff.mp hs).2

omit [FiniteDimensional ℝ E] in
theorem norm_zero_iff (v : TM) : Real.sqrt (squaredLength g v) = 0 ↔ v.snd = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (Real.sqrt_pos.mpr (g.pos _ _ hn)).ne' h
  · intro h
    rw [squaredLength,h,map_zero,Real.sqrt_zero]

omit [FiniteDimensional ℝ E] in
theorem norm_dilate (v : TM) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (squaredLength g (dilate c v)) = c * Real.sqrt (squaredLength g v) := by
  change Real.sqrt (g.inner v.proj (c • v.snd) (c • v.snd)) = _
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  rfl

namespace Neighborhood

variable {g} (N : Neighborhood g F i) [T2Space M] (z : normalSet g F i) {x : M}

def radius (x : M) := Real.sqrt (squaredLength g ((N.toChart z).symm x).val.2)

theorem radius_nonneg (x : M) : 0 ≤ N.radius z x := Real.sqrt_nonneg _

theorem radius_continuousAt (hx : x ∈ N.imageTube) : ContinuousAt (N.radius z) x :=
  ((squaredLength_smooth g).contMDiffAt.comp x (N.toChart_inverse z hx).2).continuousAt.sqrt

theorem radius_continuousOn : ContinuousOn (N.radius z) N.imageTube :=
  fun _ hx => (N.radius_continuousAt z hx).continuousWithinAt

theorem radius_onNormal {v : normalSet g F i} (hv : v ∈ N.source) :
    N.radius z (onNormal g F i v) = Real.sqrt (squaredLength g v.val.2) :=
  congrArg (fun u : normalSet g F i => Real.sqrt (squaredLength g u.val.2)) ((N.toChart z).left_inv hv)

theorem radius_image (y : Y) : N.radius z (i y) = 0 := by
  rw [← on_zero (g := g) (F := F) (i := i) y,N.radius_onNormal z (N.contains y)]
  exact (norm_zero_iff _ _).mpr rfl

theorem radius_zero_iff (hx : x ∈ N.imageTube) : N.radius z x = 0 ↔ x ∈ Set.range i := by
  constructor
  · intro hr
    let v := (N.toChart z).symm x
    have hv : v.val.2.snd = 0 := (norm_zero_iff g _).mp hr
    have he : v = zeroSection g F i v.val.1 := by
      rw [← rescale_zero v]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change v.val.2 = dilate 0 v.val.2
      simp only [dilate,zero_smul,← hv]
    refine ⟨v.val.1,?_⟩
    exact (on_zero (g := g) (F := F) (i := i) v.val.1).symm.trans
      ((congrArg (onNormal g F i) he.symm).trans ((N.toChart z).right_inv hx))
  · rintro ⟨y,rfl⟩
    exact N.radius_image z y

theorem radius_positive_iff (hx : x ∈ N.imageTube) : 0 < N.radius z x ↔ x ∉ Set.range i := by
  rw [← N.radius_zero_iff z hx]
  exact (N.radius_nonneg z x).lt_iff_ne.trans ne_comm

theorem radius_smoothAt (hx : x ∈ N.imageTube) (hr : 0 < N.radius z x) :
    ContMDiffAt JM JR ∞ (N.radius z) x := by
  have h := (squaredLength_smooth g).contMDiffAt.comp x (N.toChart_inverse z hx).2
  exact (Real.contDiffAt_sqrt (n := ∞) (Real.sqrt_pos.mp hr).ne').contMDiffAt.comp x h

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem radial_smooth (v : TM) (r : ℝ) :
    ContMDiffAt JR JT ∞ (fun t : ℝ => dilate (t / r) v) r := by
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_const,?_⟩
  simp only [dilate,TangentBundle.trivializationAt_apply,map_smul]
  have hh : ContMDiffAt JR JR ∞ (fun t : ℝ => t / r) r :=
    (contDiffAt_id.div_const r).contMDiffAt
  exact hh.smul contMDiffAt_const

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem submersion_of_path {f : M → ℝ} {r : ℝ} {γ : ℝ → M}
    (hf : ContMDiffAt JM JR ∞ f x) (hγ : ContMDiffAt JR JM ∞ γ r)
    (he : γ r = x) (hs : f ∘ γ =ᶠ[𝓝 r] id) :
    Surjective (mfderiv JM JR f x) := by
  subst x
  have h := mfderiv_comp r (hf.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,hs.fderiv_eq,fderiv_id] at h
  intro y
  exact ⟨mfderiv JR JM γ r y, DFunLike.congr_fun h.symm y⟩

/-- Local smooth right inverse obtained by varying only the normal length. -/
theorem radius_section (hx : x ∈ N.imageTube) (hr : 0 < N.radius z x) :
    ∃ γ : ℝ → M, ContMDiffAt JR JM ∞ γ (N.radius z x) ∧
      γ (N.radius z x) = x ∧ N.radius z ∘ γ =ᶠ[𝓝 (N.radius z x)] id := by
  let v := (N.toChart z).symm x
  let r := N.radius z x
  have hv : v ∈ N.source := (N.toChart z).map_target hx
  have he : rescale (r / r) v = v := by
    rw [div_self hr.ne']
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change dilate 1 v.val.2 = v.val.2
    simp only [dilate,one_smul]
  let γ : ℝ → M := fun t => onNormal g F i (rescale (t / r) v)
  refine ⟨γ,?_,?_,?_⟩
  · exact ((exponential_smooth g).contMDiffAt ((domain_open g).mem_nhds
      (N.domain _ (he.symm ▸ hv)))).comp r (radial_smooth v.val.2 r)
  · change onNormal g F i (rescale (r / r) v) = x
    rw [he]
    exact (N.toChart z).right_inv hx
  · have hc : Continuous (fun t : ℝ => rescale (t / r) v) :=
      (continuous_const.prodMk ((continuous_dilate v.val.2).comp (continuous_id.div_const r))).subtype_mk _
    have hm : ∀ᶠ t : ℝ in 𝓝 r, rescale (t / r) v ∈ N.source :=
      hc.continuousAt (N.isOpen.mem_nhds (show rescale (r/r) v ∈ N.source by rwa [he]))
    filter_upwards [hm,lt_mem_nhds hr] with t ht ht'
    change N.radius z (onNormal g F i (rescale (t / r) v)) = t
    rw [N.radius_onNormal z ht]
    exact (norm_dilate g v.val.2 (div_nonneg ht'.le hr.le)).trans (div_mul_cancel₀ t hr.ne')

theorem radius_surjective (hx : x ∈ N.imageTube) (hr : 0 < N.radius z x) :
    Surjective (mfderiv JM JR (N.radius z) x) := by
  obtain ⟨γ,hγ,he,hs⟩ := N.radius_section z hx hr
  exact submersion_of_path (N.radius_smoothAt z hx hr) hγ he hs

end Neighborhood
end ANNS.NormalTube
#print axioms ANNS.NormalTube.Neighborhood.radius_smoothAt
#print axioms ANNS.NormalTube.Neighborhood.radius_zero_iff
#print axioms ANNS.NormalTube.Neighborhood.radius_continuousAt
#print axioms ANNS.NormalTube.Neighborhood.radius_surjective
#print axioms ANNS.NormalTube.Neighborhood.radius_section