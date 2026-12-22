import DPKPLeading
import DPBertiniPoint

/-! # §2.2. Dimension and a basis from the two numerical identities -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd

theorem dimension_of_numbers : Module.finrank ℂ (Global T.L) = r+2 := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  exact sections_of_top_difference b hm hp he
    ((back_difference T (r+2)).symm.trans (leading (T := T) b g hg 1)) hd

theorem system_of_numbers :
    ∃ s : Fin (r+2) → sec T.L.sheaf ⊤, Down.Bertini.Complete s :=
  sections_of_finrank (T := T) (dimension_of_numbers b hm hp he hd)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.dimension_of_numbers
#print axioms KT3.CI.DP.Hilbert.system_of_numbers
