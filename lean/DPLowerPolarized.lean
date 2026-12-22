import DPLowerLift
import ANNS.ChapterIII.KodairaEmbeddingTheorem

/-! # §2.2. The downstairs complete intersection for the chosen ample polarization -/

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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open KodairaEmbedding

variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))
    [CompactSpace (V (Fin.last (r+1))).X] [Nonempty (V 0).X]
    (b : ∀ j, (V j).A.Pure (j.val+1))
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power (V (Fin.last (r+1))).L m))
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)

include b hm hp he

theorem tuple_of_ample (bx : (V (Fin.last (r+1))).A.Pure (1+(r+1))) :
    ∃ s : Fin (r+1) → sec (V (Fin.last (r+1))).L.sheaf ⊤,
      IsTransverse (curve V cuts) bx s ∧ NoOtherZeros (curve V cuts) s := by
  let : T2Space (V (Fin.last (r+1))).X := (cuts (Fin.last r)).t2
  obtain ⟨h,hp'⟩ := positive_of_veryAmple_power (V (Fin.last (r+1))).L hm hp
  obtain ⟨P⟩ := sections_of_polarization V cuts b h hp' he
  exact ⟨P.top,P.result bx⟩

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.tuple_of_ample
