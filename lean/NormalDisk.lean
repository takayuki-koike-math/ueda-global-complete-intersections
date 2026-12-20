module

public import NormalRadius

/-! # Compact normal disk bundles and a uniform tubular radius -/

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


private theorem compact_bound {B : Type*} [TopologicalSpace B]
    {K : Set B} (hK : IsCompact K) {r : B → ℝ} (hr : Continuous r)
    (hz : ∀ x, r x = 0 → x ∈ interior K) (hn : ∀ x, 0 ≤ r x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, r x ≤ t → x ∈ interior K := by
  by_cases h : (K ∩ (interior K)ᶜ).Nonempty
  · obtain ⟨x,hx,hm⟩ := (hK.inter_right isOpen_interior.isClosed_compl).exists_isMinOn h hr.continuousOn
    have hp : 0 < r x := lt_of_le_of_ne (hn x) (fun he => hx.2 (hz x he.symm))
    refine ⟨r x / 2,half_pos hp,fun y hy ht => ?_⟩
    by_contra hc
    exact (not_lt.mpr (hm (show y ∈ K ∩ (interior K)ᶜ from ⟨hy,hc⟩)))
      (ht.trans_lt (half_lt_self hp))
  · exact ⟨1,one_pos,fun y hy _ => Classical.byContradiction fun hc => h ⟨y,hy,hc⟩⟩

private theorem segment_inside {B : Type*} [TopologicalSpace B] {K : Set B}
    (hK : IsClosed K) {p : ℝ → B} (hp : Continuous p) (h0 : p 0 ∈ interior K)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, p s ∈ K → p s ∈ interior K) : p 1 ∈ K := by
  by_contra h1
  have hc : Icc (0 : ℝ) 1 ⊆ (p ⁻¹' interior K) ∪ (p ⁻¹' Kᶜ) := by
    intro s hs
    by_cases hk : p s ∈ K
    · exact Or.inl (h s hs hk)
    · exact Or.inr hk
  obtain ⟨s,_,hs,hn⟩ := isPreconnected_Icc _ _
    (isOpen_interior.preimage hp) (hK.isOpen_compl.preimage hp) hc
    ⟨0,left_mem_Icc.mpr zero_le_one,h0⟩ ⟨1,right_mem_Icc.mpr zero_le_one,h1⟩
  exact hn (interior_subset hs)

def normalLength : normalSet g F i → ℝ :=
  fun v => Real.sqrt (squaredLength g v.val.2)

def normalDisk (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (r : ℝ) : Set (normalSet g F i) :=
  {v | normalLength g v ≤ r}

omit [FiniteDimensional ℝ E] in
theorem normalLength_continuous :
    Continuous (normalLength g : normalSet g F i → ℝ) :=
  ((squaredLength_smooth g).continuous.comp continuous_subtypeVal.snd).sqrt

variable {g}

omit [FiniteDimensional ℝ E] in
theorem rescale_one (v : normalSet g F i) : rescale 1 v = v := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change dilate 1 v.val.2 = v.val.2
  simp only [dilate,one_smul]

omit [FiniteDimensional ℝ E] in
theorem normalLength_zero {v : normalSet g F i} (h : normalLength g v = 0) :
    v = zeroSection g F i v.val.1 := by
  have hv := (norm_zero_iff g v.val.2).mp h
  rw [← rescale_zero v]
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change v.val.2 = dilate 0 v.val.2
  simp only [dilate,zero_smul,← hv]

namespace Neighborhood
variable (N : Neighborhood g F i) [T2Space M]

include N in
theorem base_injective : Injective i := by
  intro y w h
  have he : onNormal g F i (zeroSection g F i y) = onNormal g F i (zeroSection g F i w) := by
    rw [on_zero,on_zero,h]
  exact congrArg (fun v : normalSet g F i => v.val.1) (N.injective (N.contains y) (N.contains w) he)

/-- The normal projection, extended arbitrarily off the tube. -/
def projection (z : normalSet g F i) (x : M) : Y := ((N.toChart z).symm x).val.1

theorem projection_smoothAt (z : normalSet g F i) {x : M} (hx : x ∈ N.imageTube) :
    ContMDiffAt JM 𝓘(ℝ,F) ∞ (N.projection z) x := (N.toChart_inverse z hx).1

theorem projection_image (z : normalSet g F i) (y : Y) : N.projection z (i y) = y := by
  have h := (N.toChart z).left_inv (N.contains y)
  rw [show (N.toChart z) (zeroSection g F i y) = i y from on_zero y] at h
  exact congrArg (fun v : normalSet g F i => v.val.1) h

theorem projection_sublevel (z : normalSet g F i) {r : ℝ} (hr : 0 < r) :
    range i ⊆ {x : M | x ∈ N.imageTube ∧ N.radius z x < r} ∧
    ContMDiffOn JM 𝓘(ℝ,F) ∞ (N.projection z) {x : M | x ∈ N.imageTube ∧ N.radius z x < r} ∧
    LeftInverse (N.projection z) i := by
  refine ⟨?_,fun x hx => (N.projection_smoothAt z hx.1).contMDiffWithinAt,N.projection_image z⟩
  rintro _ ⟨y,rfl⟩
  exact ⟨N.contains_image y,by rw [N.radius_image z y]; exact hr⟩

theorem closed_sublevel_eq (z : normalSet g F i) {r : ℝ} (h : normalDisk g F i r ⊆ N.source) :
    {x : M | x ∈ N.imageTube ∧ N.radius z x ≤ r} = (onNormal g F i) '' normalDisk g F i r := by
  ext x
  constructor
  · intro hx
    exact ⟨(N.toChart z).symm x,hx.2,(N.toChart z).right_inv hx.1⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,h hv,rfl⟩,(N.radius_onNormal z (h hv)).le.trans hv⟩

variable [CompactSpace Y] (hi : Continuous i)

include hi in
/-- A single closed normal disk bundle fits in the open tube and is compact. -/
theorem uniform_disk : ∃ r : ℝ, 0 < r ∧ normalDisk g F i r ⊆ N.source ∧
    IsCompact (normalDisk g F i r) := by
  let : T2Space Y := T2Space.of_injective_continuous N.base_injective hi
  let : T2Space (TangentBundle 𝓘(ℝ,E) M) := tangent_hausdorff
  let := N.atlasModel.chartedSpace
  let : LocallyCompactSpace (normalSet g F i) := ChartedSpace.locallyCompactSpace E _
  have hz : Continuous (zeroVector (E:=E) (M:=M)) :=
    Bundle.Trivialization.continuous_zeroSection ℝ (F:=E) (E:=fun x : M ↦ TangentSpace JM x)
  have hc : Continuous (zeroSection g F i) :=
    (continuous_id.prodMk (hz.comp hi)).subtype_mk _
  obtain ⟨K,hK,h0,hsub⟩ := exists_compact_between (isCompact_range hc) N.isOpen
    (range_subset_iff.mpr N.contains)
  have hr : Continuous (normalLength g : normalSet g F i → ℝ) := normalLength_continuous g
  obtain ⟨r,hp,ht⟩ := compact_bound hK hr
    (fun v hv => h0 ⟨_,(normalLength_zero hv).symm⟩) (fun _ => Real.sqrt_nonneg _)
  have hd : normalDisk g F i r ⊆ K := by
    intro v hv
    have hs : Continuous (fun s : ℝ => rescale s v) :=
      (continuous_const.prodMk (continuous_dilate v.val.2)).subtype_mk _
    have hh : rescale 0 v ∈ interior K := by rw [rescale_zero]; exact h0 ⟨_,rfl⟩
    rw [← rescale_one v]
    apply segment_inside hK.isClosed hs hh
    intro s hsi hsk
    apply ht _ hsk
    exact (norm_dilate g v.val.2 hsi.1).le.trans
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hsi.2).trans hv)
  exact ⟨r,hp,hd.trans hsub,hK.of_isClosed_subset (isClosed_le hr continuous_const) hd⟩

include hi N in
theorem disk_compact (r : ℝ) : IsCompact (normalDisk g F i r) := by
  obtain ⟨t,ht,_,hk⟩ := N.uniform_disk hi
  have hr : Continuous (normalLength g : normalSet g F i → ℝ) := normalLength_continuous g
  let c := t / (|r|+1)
  have hc : 0 < c := by unfold c; positivity
  refine (hk.image (rescale_continuous c⁻¹)).of_isClosed_subset (isClosed_le hr continuous_const) ?_
  intro v hv
  refine ⟨rescale c v,?_,?_⟩
  · calc
      normalLength g (rescale c v) = c * normalLength g v := norm_dilate _ _ hc.le
      _ ≤ c * (|r|+1) := mul_le_mul_of_nonneg_left ((show normalLength g v ≤ r from hv).trans (by linarith [le_abs_self r])) hc.le
      _ = t := div_mul_cancel₀ t (by positivity)
  · exact (scaleEquiv (g:=g) (i:=i) (F:=F) c hc.ne').left_inv v

include hi in
theorem closed_sublevel_compact (z : normalSet g F i) {r : ℝ} (h : normalDisk g F i r ⊆ N.source) :
    IsCompact {x : M | x ∈ N.imageTube ∧ N.radius z x ≤ r} := by
  rw [N.closed_sublevel_eq z h]
  exact (N.disk_compact hi r).image_of_continuousOn ((N.toChart z).continuousOn.mono h)

end Neighborhood
end ANNS.NormalTube
#print axioms ANNS.NormalTube.Neighborhood.uniform_disk
#print axioms ANNS.NormalTube.Neighborhood.base_injective
#print axioms ANNS.NormalTube.Neighborhood.disk_compact
#print axioms ANNS.NormalTube.Neighborhood.closed_sublevel_eq
#print axioms ANNS.NormalTube.Neighborhood.closed_sublevel_compact
#print axioms ANNS.NormalTube.Neighborhood.projection_sublevel
#print axioms ANNS.NormalTube.Neighborhood.projection_smoothAt
#print axioms ANNS.NormalTube.Neighborhood.projection_image