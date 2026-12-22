import DPUpFlagImmersion
import CIOverlapStalk
import ANNS.ChapterIII.AdjunctionImmersion
import ANNS.ChapterIII.ClosedStalkCriterion

/-! # §5. A closed holomorphic immersion presents the image as a closed subspace -/
open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open QuotientCoherence (germAt)
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Up
noncomputable section
variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {A : Atlas Y} {B : Atlas X} {p : Y} {q : X} {n m : ℕ}

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

theorem immersion_surjective (i : A.object ⟶ B.object)
    (hf : A.Immersion B (show Y → X from i.val.base)) (y : Y) :
    Function.Surjective (i.val.stalkMap y) := by
  let f : Y → X := i.val.base
  obtain ⟨g,hg,he⟩ := (hf y).retraction
  have hy : g (f y) = y := he.eq_of_nhds
  intro b
  obtain ⟨U,hu,s,rfl⟩ := Jet.represent A y b
  have hr : A.Good (Atlas.extend s) (g (f y)) := by rw [hy]; exact Atlas.extend_good _ hu
  obtain ⟨V,hv,t,ht⟩ := Jet.represent_good (hr.comp hg)
  refine ⟨germAt B.object hv t,?_⟩
  change sharp i y (germAt B.object hv t) = germAt A.object hu s
  rw [sharp_germ]
  let W := Functions.pre (Functions.base i) V
  let r : A.Ring W := i.val.c.app (op V) t
  have hw : y ∈ W := hv
  apply (Jet.germ_equal hw hu r s).mpr
  filter_upwards [he,(hf y).1.1.eventually ht,W.isOpen.eventually_mem hw] with z hz hz' hw'
  have he' : g (f z) = z := hz
  have he'' : Atlas.extend t (f z) = Atlas.extend s (g (f z)) := hz'
  exact (Atlas.extend_eq r ⟨z,hw'⟩).trans ((Atlas.pullback i V t ⟨z,hw'⟩).trans
    ((Atlas.extend_eq t ⟨f z,hw'⟩).symm.trans (he''.trans (congrArg (Atlas.extend s) he'))))

theorem closed_immersion (i : A.object ⟶ B.object)
    (hf : A.Immersion B (show Y → X from i.val.base))
    (ht : Topology.IsClosedEmbedding (show Y → X from i.val.base)) :
    ClosedEmbedding.Presentation i :=
  ClosedCriterion.presentation i ht (immersion_surjective i hf)

variable (c : Center A p n) (d : Center B q m) (f : Y → X)
    [T2Space Y] [T2Space X] [CompactSpace Y]

theorem lift_closed (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding (lift c d f) := by
  let := d.separated
  let : CompactSpace c.space := by
    constructor
    simpa only [Set.preimage_univ] using c.proper.isCompact_preimage isCompact_univ
  exact (lift_regular c d f h hf ht).continuous.isClosedEmbedding
    (lift_injective c d f h hf ht)

theorem lift_range (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f) :
    Set.range (lift c d f) = Strict.transform d (Set.range f) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    have hh := (Strict.transform_closed d (Set.range f)).preimage (lift_regular c d f h hf ht).continuous
    refine closure_minimal ?_ hh (c.dense z)
    intro w hw
    change lift c d f w ∈ Strict.transform d (Set.range f)
    apply subset_closure
    change d.proj (lift c d f w) ≠ q ∧ d.proj (lift c d f w) ∈ Set.range f
    rw [proj_lift]
    exact ⟨fun he => hw (ht.injective (he.trans h.symm)),⟨_,rfl⟩⟩
  apply closure_minimal _ (lift_closed c d f h hf ht).isClosed_range
  rintro z ⟨hz,y,hy⟩
  refine ⟨c.outer.symm y,Eq.symm (away_inj hz ?_)⟩
  change d.proj z = d.proj (lift c d f (c.outer.symm y))
  rw [proj_lift,c.proj_outer,hy]

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.closed_immersion
#print axioms KT3.CI.DP.Up.lift_closed
#print axioms KT3.CI.DP.Up.lift_range
