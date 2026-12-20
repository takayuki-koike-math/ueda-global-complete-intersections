import LinearAngularFrame

/-! # Orthogonal linear frames with smooth closed normal disk coordinates -/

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
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "JD" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)


variable [T2Space M]


open LocalPlane
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace DiskTube

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] (T : DiskTube g F i)

/-- The normal exponential and its inverse are smooth up to and including the
closed disk, since it lies in the open source of the tubular neighbourhood. -/
theorem exists_linear_inverse_closed (hi : Manifold.IsSmoothEmbedding JY JM ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ (V : AngularFrame g F i) (U : Set Y), IsOpen U ∧ p ∈ U ∧ V.IsLinear ∧
      (∀ y ∈ U, ∀ z : ℂ, ContinuousAt V.e (y,z)) ∧
      ∀ q : Y × ℂ, q.1 ∈ U → ‖q.2‖ ≤ T.bound →
        ContMDiffAt JD JM ∞ V.exponentialMap q ∧
        ContMDiffAt JM JD ∞ (V.e.symm ∘ (T.N.toChart T.z).symm) (V.exponentialMap q) ∧
        Function.Bijective (mfderiv JD JM V.exponentialMap q) := by
  obtain ⟨u,v,h⟩ := exists_local_pair g hi hdim p
  choose L hL hspan using fun y => adapted_plane g y (u y) (v y) (finrank_perpendicular g hi hdim y)
  let V : AngularFrame g F i := ⟨planeEquiv g L,fun _ => rfl,fun q => hL q.1 q.2⟩
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp h
  have ht (y : Y) (hy : y ∈ U) (z : ℂ) :
      ContMDiffAt JD JT ∞ (fun q => (V.e q).val.2) (y,z) := by
    apply (smooth_plane_eval u v (hU hy).1 (hU hy).2.1 z).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (y,z)).eventually (ho.mem_nhds hy)] with q hq
    exact congrArg (fun w : ↥(perpendicular g F i q.1) => (⟨i q.1,w.val⟩ : TM))
      ((hspan q.1 (hU hq).2.2).1 q.2)
  have hc (y : Y) (hy : y ∈ U) (z : ℂ) : ContinuousAt V.e (y,z) := by
    have ht' : ContinuousAt (fun q => (V.e q).val) (y,z) :=
      continuousAt_fst.prodMk (ht y hy z).continuousAt
    exact IsInducing.subtypeVal.continuousAt_iff.mpr ht'
  refine ⟨V,U,ho,hp,⟨L,rfl⟩,hc,?_⟩
  intro q hy hr
  have hf := V.exponentialMap_smoothAt T hr (ht q.1 hy q.2)
  let d := (T.N.toChart T.z).symm
  have hv := V.exponentialMap_in_tube T hr
  have hx : V.exponentialMap q ∈ T.N.imageTube := ⟨V.e q,hv,rfl⟩
  have hb : (d (V.exponentialMap q)).val.1 = q.1 :=
    (congrArg (fun w : normalSet g F i => w.val.1) ((T.N.toChart T.z).left_inv hv)).trans (V.base q)
  have hw : (d (V.exponentialMap q)).val.1 ∈ U := hb.symm ▸ hy
  have hd := T.N.toChart_inverse T.z hx
  have hk : ContMDiffAt JM JD ∞ (V.e.symm ∘ d) (V.exponentialMap q) := by
    apply (smooth_read g u v d hd (hU hw).1 (hU hw).2.1).congr_of_eventuallyEq
    filter_upwards [hd.1.continuousAt.eventually (ho.mem_nhds hw)] with x hx
    exact Prod.ext rfl ((hspan (d x).val.1 (hU hx).2.2).2
      ⟨(d x).val.2.snd,(mem_perpendicular g _ _).mpr (d x).property.2⟩)
  refine ⟨hf,hk,bijective_normal_derivative hdim hf hk ?_⟩
  filter_upwards [(hc q.1 hy q.2).preimage_mem_nhds (T.N.isOpen.mem_nhds hv)] with w hw
  exact T.N.normal_left T.z V.e hw

end DiskTube
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.DiskTube.exists_linear_inverse_closed
