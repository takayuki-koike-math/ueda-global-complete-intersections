import LinearFrameRestriction
import LinearRescale
import CorrectionDefining
import DenseForm

/-! # From the corrected hypersurface equations to the unitary divisor line -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q n : ℕ}
    {J : Type} {U : J → Opens Y}
    {x : X}

open KT3.IdealSequence KT3.LaurentFamily HolBundle
open AnalyticGeometry.Potentials.FlatLines AnalyticGeometry.Cartier.Pullback
open KT3.SerreRestriction.StepTwo KT3.Laurent KT3.Leading ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext

theorem FlatNear.dual (L : HolBundle.Object AX 1) (h : FlatNear i L.sheaf) :
    FlatNear i (Line.dual L).sheaf := by
  obtain ⟨V,hv,hf⟩ := h.restrict L.rank
  let l := KodairaEmbedding.AlongOpen.incl AX V
  let B := AX.openAtlas V
  apply FlatOn.flatNear (V := V) (Line.dual L).rank _ hv
  obtain ⟨u,hu⟩ := (sheaf_image_iff (R := B.object)
    (FramePullback.invertible (ringed l) L.rank)).mpr hf
  apply (sheaf_image_iff (R := B.object)
    (FramePullback.invertible (ringed l) (Line.dual L).rank)).mp
  refine ⟨-u,?_⟩
  rw [map_neg,hu,← Intersection.restrict_apply l L.rank,
    ← Intersection.restrict_apply l (Line.dual L).rank]
  change -Intersection.restrictLine l (Line.cl L) =
    Intersection.restrictLine l (Line.cl (Line.dual L))
  rw [Line.dual_class,map_neg]

/-- Rescaling an ideal frame by the inverse of the holomorphic unit
produces precisely the corrected equation as its generator. -/
theorem corrected_frame {W T : Opens X} (a : Frame (sheaf i) T) (hw : W ≤ T)
    {g u : X → ℂ} (h : ∀ x ∈ W, AX.Good g x ∧ g x ≠ 0 ∧
      Atlas.extend (eqn a) x = g x * u x) :
    ∃ b : Frame (sheaf i) W, ∀ x ∈ W, Atlas.extend (eqn b) x = u x := by
  have hg (x : X) (hx : x ∈ W) : AX.Good (fun z => (g z)⁻¹) x := by
    have hn : (g ∘ (AX.chart x).e.symm) ((AX.chart x).e x) ≠ 0 := by
      rw [Function.comp_apply,(AX.chart x).e.left_inv (AX.mem x)]
      exact (h x hx).2.1
    exact AnalyticAt.inv (h x hx).1 hn
  obtain ⟨b,hb⟩ := frame_of_unit a hw hg (fun x hx => inv_ne_zero (h x hx).2.1)
  refine ⟨b,fun x hx => ?_⟩
  have he : Atlas.extend (eqn b) x = ratio a b x * Atlas.extend (eqn a) x :=
    (op_eq a b (hw hx) hx).self_of_nhds
  rw [he,hb x hx,(h x hx).2.2,inv_mul_cancel_left₀ (h x hx).2.1]

variable [T2Space X] [SecondCountableTopology X]
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))

include hi bx by' in
theorem ratio_unit_of_eqn {W T : Opens X} (a : Frame (sheaf i) W) (b : Frame (sheaf i) T)
    (h : ∀ z ∈ W ⊓ T, ‖Atlas.extend (eqn a) z‖ = ‖Atlas.extend (eqn b) z‖)
    (ha : x ∈ W) (hb : x ∈ T) : ‖ratio a b x‖ = 1 := by
  have hx : x ∈ W ⊓ T := ⟨ha,hb⟩
  have hg : AX.Good (ratio a b) x := Atlas.extend_good (A := AX) (W := W ⊓ T) _ hx
  let S := (Set.range i.val.base)ᶜ
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_outside_pure hi bx by' x)
  refine tendsto_nhds_unique_of_eventuallyEq
    (hg.continuousAt.norm.tendsto.mono_left (show 𝓝[S] x ≤ 𝓝 x from nhdsWithin_le_nhds))
    tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((W ⊓ T).isOpen.mem_nhds hx)]
    with z hz hzt
  have he : Atlas.extend (eqn b) z = ratio a b z * Atlas.extend (eqn a) z :=
    (op_eq a b hzt.1 hzt.2).self_of_nhds
  have hn := mt (eqn_zero_iff hi a hzt.1).mp hz
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hn)
  change ‖ratio a b z‖ * _ = 1 * _
  rw [one_mul,← norm_mul,← he,h z hzt]

/-- The exact system of §4 gives the genuine dual of the ideal line,
on the same open union as the corrected equations. -/
theorem divisor_of_defining {P : ProductCover i U n}
    {M : Edges P.W Torus} {f : ProductCover.Site U → ℕ → ℂ} {r : ℝ} {V : J → Set Y}
    (d : P.DefiningSystem M f r V) :
    FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  apply FlatNear.dual
  apply (FlatNear.iso i (rank_one hi bx by') (idealLine hi bx by').rank
    ⟨idealLineIso hi bx by'⟩).mp
  obtain ⟨W,hw,_,hcov,hd,ht⟩ := d
  have hh (j : J) (x : X) (hx : x ∈ W j) :
      AX.Good (P.generatorUnit f j) x ∧ P.generatorUnit f j x ≠ 0 ∧
      Atlas.extend (eqn (P.frame j)) x = P.generatorUnit f j x * P.corrected f j x := by
    obtain ⟨_,_,_,_,ha,hb,hc,_⟩ := hd j x hx
    exact ⟨ha,hb,hc⟩
  choose b hb using fun j => corrected_frame (P.frame j) (hw j) (hh j)
  apply FlatOn.flatNear (V := iSup W) (rank_one hi bx by') _ hcov
  apply flat_of_frames (rank_one hi bx by') W b (fun y => Opens.mem_iSup.mp y.property)
  intro j k x _ hj hk
  apply ratio_unit_of_eqn hi bx by' (b j) (b k) _ hj hk
  intro z hz
  rw [hb j z hz.1,hb k z hz.2,← (ht j k z hz).1,norm_mul,
    show ‖transition M j k z‖ = 1 from point_norm _,one_mul]

end
end KT3.CI
#print axioms KT3.CI.FlatNear.dual
#print axioms KT3.CI.corrected_frame
#print axioms KT3.CI.ratio_unit_of_eqn
#print axioms KT3.CI.divisor_of_defining
