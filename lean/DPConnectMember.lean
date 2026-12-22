import DPConnectDisk
import DPPositiveFlag

/-! # §2.2. A connected intermediate member inherits the polarization -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
variable {T : Stage} {r : ℕ}


variable {S : Set T.X} {n : ℕ}

open KodairaEmbedding

theorem Member.positive (B : Member T S n)
    (h : T.L.data.Metric) (hp : h.IsPositive) :
    ∃ m : B.V.L.data.Metric, m.IsPositive := by
  let g := ResidueStalks.immersion B.closed
  have he : B.incl = Atlas.morphism g.regular := Atlas.unique g.regular (fun _ => rfl)
  have hu : Isomorphic (T.L.data.pullObject g.regular) B.V.L := by
    apply (Line.eq_iff _ _).mp
    rw [← Adjunction.pull_class,← he]
    exact B.line
  obtain ⟨u⟩ := hu
  exact ⟨_,MetricTransfer.positive g u h hp⟩


variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]
    {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)} (h : FullRank s b)

include h in
theorem FullRank.liftable (j : Fin (r+2)) (hc : ConnectedSpace (partialZero s j.val)) :
    ∃ B : Member T (partialZero s j.val) (j.val+1), B.Lifts := by
  by_cases hj : j.val < r+1
  · obtain ⟨a,ha⟩ := h.submanifold ⟨j.val,hj⟩
    refine ⟨Member.sub a ha hc,?_⟩
    intro x f ef hf hm
    let S := partialZero s j.val
    let g (t : H 1) : S := if ht : f t ∈ S then ⟨f t,ht⟩ else x
    have eg : (Subtype.val ∘ g) =ᶠ[𝓝 0] f := by
      filter_upwards [hm] with t ht
      change f t ∈ S at ht
      simp only [Function.comp_apply,g,dite_eq_left ht]
    have hg : (Atlas.plain 1).RegularAt a.atlas g 0 :=
      (a.regularAt_iff g 0).mpr (hf.congr eg.symm)
    exact ⟨g,Subtype.ext (eg.eq_of_nhds.trans ef),hg,eg⟩
  · refine ⟨Member.ambient (by rw [show j.val = r+1 by omega,partial_top])
      (by rw [show j.val = r+1 by omega]; exact b),?_⟩
    intro x f ef hf _
    exact ⟨f,ef,hf,Eventually.of_forall fun _ => rfl⟩
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Member.positive
#print axioms KT3.CI.DP.Down.FullRank.liftable
