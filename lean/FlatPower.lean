import FlatPicardPull
import FlatCharacters

/-! # Positive tensor powers and the nonextension condition -/
open CategoryTheory TopologicalSpace Opposite
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle AnalyticGeometry
open Potentials.FlatLines OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.FlatPicard
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}

variable {f : Y → X} (hf : A.Regular AX f)
    (L : HolBundle.Object A 1) (z : Cech.Class Y Torus)

/-- Nonextension stated with actual holomorphic isomorphisms. -/
def NoExtension (hf : A.Regular AX f) (L : HolBundle.Object A 1) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ F : HolBundle.Object AX 1, HasFlatStructure F →
    ¬ Isomorphic (F.data.pullObject hf) (Line.power L m)

theorem pull_class (F : HolBundle.Object AX 1) {u : Cech.Class X Torus}
    (hu : sheafI AX.object u = Line.cl F) :
    Line.cl (F.data.pullObject hf) = sheafI A.object (pullConstant (Adjunction.base hf) Torus 1 u) := by
  rw [← Adjunction.pull_class,← hu,pull]

theorem power_class (hz : sheafI A.object z = Line.cl L) (m : ℕ) :
    Line.cl (Line.power L m) = sheafI A.object (m • z) := by
  rw [Line.power_class,← hz,map_nsmul]

theorem class_exclusion (hz : sheafI A.object z = Line.cl L) (h : NoExtension hf L) :
    ∀ m : ℕ, 0 < m → ∀ u, pullConstant (Adjunction.base hf) Torus 1 u ≠ m • z := by
  intro m hm u e
  apply h m hm (realize AX u) (realize_flat AX u)
  apply (Line.eq_iff _ _).mp
  rw [pull_class hf _ (realize_class AX u).symm,power_class L z hz,e]

theorem exclusion_iff [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (hz : sheafI A.object z = Line.cl L) :
    NoExtension hf L ↔
      ∀ m : ℕ, 0 < m → ∀ u, pullConstant (Adjunction.base hf) Torus 1 u ≠ m • z := by
  refine ⟨class_exclusion hf L z hz,?_⟩
  intro h m hm F hF e
  obtain ⟨u,hu⟩ := character AX F hF
  apply h m hm u
  apply injective A
  rw [← pull_class hf F hu,← power_class L z hz]
  exact (Line.eq_iff _ _).mpr e

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.pull_class
#print axioms KT3.FlatPicard.power_class
#print axioms KT3.FlatPicard.class_exclusion
#print axioms KT3.FlatPicard.exclusion_iff
