module

public import DiskTube
public import BorelFrames

/-! # Uniform normal disks over a subordinate finite cover

A compact ambient manifold allows a single neighborhood of radius zero
for all angular directions and all patches in a finite subcover.
No continuous trivialization of the normal bundle is needed. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600

namespace ANNS.NormalTube.DiskTube
open Bundle NormalGeometry FiberRotation
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y] [T2Space Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M]
    {g : NativeMetric E M} {i : Y → M} (T : DiskTube g F i)

/-- Compactness of the closed disk disjoint from the interior of the patch
gives a forbidden closed subset of the base times the radial parameter. -/
theorem patch_near {y : Y} {U : Set M} (h : U ∈ 𝓝 (i y)) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∀ᶠ r in 𝓝 (0:ℝ), ∀ x, T.N.projection T.z x ∈ W → T.radius x = r → x ∈ U := by
  let K := {x | T.radius x ≤ T.bound / 2} ∩ (interior U)ᶜ
  have hk : IsCompact K :=
    ((isClosed_le T.radius_continuous continuous_const).inter
      isOpen_interior.isClosed_compl).isCompact
  let f : M → Y × ℝ := fun x => (T.N.projection T.z x,T.radius x)
  have hf : ContinuousOn f K := by
    refine ContinuousOn.prodMk ?_ T.radius_continuous.continuousOn
    intro x hx
    exact (T.N.projection_smoothAt T.z
      (T.in_tube (lt_of_le_of_lt hx.1 (half_lt_self T.pos)))).continuousAt.continuousWithinAt
  have hb : (y, (0:ℝ)) ∈ (f '' K)ᶜ := by
    rintro ⟨x,hx,he⟩
    have hr : T.radius x = 0 := congrArg Prod.snd he
    have hy : T.N.projection T.z x = y := congrArg Prod.fst he
    have hx' : x ∈ range i := by
      by_contra hn
      exact (T.positive hn).ne' hr
    obtain ⟨z,rfl⟩ := hx'
    rw [T.N.projection_image] at hy
    subst z
    exact hx.2 (mem_interior_iff_mem_nhds.mpr h)
  obtain ⟨W,hW,V,hV,hs⟩ := mem_nhds_prod_iff.mp
    ((hk.image_of_continuousOn hf).isClosed.isOpen_compl.mem_nhds hb)
  refine ⟨interior W,isOpen_interior,mem_interior_iff_mem_nhds.mpr hW,?_⟩
  filter_upwards [hV,gt_mem_nhds (half_pos T.pos)] with r hr hr'
  intro x hx he
  by_contra hn
  have hh : f x ∈ W ×ˢ V := ⟨interior_subset hx,Set.mem_of_eq_of_mem he hr⟩
  exact hs hh ⟨x,⟨he.le.trans hr'.le,fun h' => hn (interior_subset h')⟩,rfl⟩

theorem patch_cover (U : Y → Set M) (h : ∀ y, U y ∈ 𝓝 (i y)) :
    ∃ W : Y → Set Y, (∀ y, IsOpen (W y)) ∧ (∀ y, y ∈ W y) ∧
      ∀ D : FrameChoice W, ∀ᶠ r in 𝓝 (0:ℝ), ∀ k : Fin D.count, ∀ x,
        T.N.projection T.z x ∈ W (D.chart k) → T.radius x = r → x ∈ U (D.chart k) := by
  choose W ho hw hs using fun y => T.patch_near (h y)
  exact ⟨W,ho,hw,fun D => eventually_all.mpr fun k => hs (D.chart k)⟩

theorem patch_selection [CompactSpace Y] (U : Y → Set M) (h : ∀ y, U y ∈ 𝓝 (i y)) :
    ∃ (W : Y → Set Y) (D : FrameChoice W),
      (∀ y, i y ∈ U (D.index y)) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), ∀ y x, T.N.projection T.z x = y → T.radius x = r → x ∈ U (D.index y) := by
  obtain ⟨W,ho,hw,hs⟩ := T.patch_cover U h
  let D := FrameChoice.ofCompact W ho (fun y => ⟨y,hw y⟩)
  refine ⟨W,D,fun y => ?_,?_⟩
  · exact (hs D).self_of_nhds (D.first y) (i y)
      ((T.N.projection_image T.z y).symm ▸ D.mem y) (T.radius_image y)
  · filter_upwards [hs D] with r hr
    intro y x hy hx
    exact hr (D.first y) x (by rw [hy]; exact D.mem y) hx

end ANNS.NormalTube.DiskTube

#print axioms ANNS.NormalTube.DiskTube.patch_near
#print axioms ANNS.NormalTube.DiskTube.patch_cover
#print axioms ANNS.NormalTube.DiskTube.patch_selection
