import VanishingIdeal
import IdealRank
import CanonicalDual

/-! # Both vanishings in v5, Lemma 4.3. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.Picard HolBundle Serre

namespace KT3.IdealSequence
noncomputable section

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {A : Atlas X} {B : Atlas Y} {d : ℕ} {b : A.Pure (d+1)}
    (i : B.object ⟶ A.object)

abbrev sheaf : Coefficients A := (defining i).asModule

/-- The sheaf of top forms with at most a simple pole along the divisor. -/
abbrev pole (b : A.Pure (d+1)) : Coefficients A := twist b (sheaf i)

theorem vanishings (hi : ClosedEmbedding.Presentation i)
    [SecondCountableTopology X] (hY : B.Pure d)
    (g : Fundamental.Metric b)
    (hin : Function.Injective (Sheaf.H.map (restriction i) 1)) :
    Subsingleton (Group A (sheaf i) 1) ∧ Subsingleton (Group A (pole i b) d) := by
  have hr : Modules.Rank (sheaf i) 1 := rank_one hi b hY
  have hs := defining_zero i hi hin
  have hz : Subsingleton (Group A (sheaf i) 1) := ⟨fun _ _ =>
    (Underlying.compare (sheaf i) 1).injective (hs.elim _ _)⟩
  exact ⟨hz, CanonicalDual.twist_zero (E := Gluing.ofModule (A := A) hr)
    (Gluing.sectionIso (A := A) hr) g (Nat.add_comm 1 d) hz⟩

end
end KT3.IdealSequence
#print axioms KT3.IdealSequence.vanishings
