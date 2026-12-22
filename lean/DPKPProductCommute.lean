import DPKPProduct
import DPKPParts
import SliceLocus

/-! # §2.1. Multiplication descends through the preceding cuts -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding
open scoped Topology Classical TensorProduct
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

variable {T : Stage}

theorem times_comm (s t : sec T.L.sheaf ⊤) (k : ℕ) (u : Global (Line.power T.L k)) :
    times s (k+1) (times t k u) = times t (k+1) (times s k u) := by
  apply Subtype.ext
  funext y
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank y.val
  let z : W := ⟨y.val,hw⟩
  change KodairaEmbedding.ev (Line.power T.L (k+1+1)) z.val (times s (k+1) (times t k u)) =
    KodairaEmbedding.ev (Line.power T.L (k+1+1)) z.val (times t (k+1) (times s k u))
  simp only [times_value,sectionAt_coord s a le_rfl z,sectionAt_coord t a le_rfl z,
    TensorProduct.tmul_smul,← TensorProduct.smul_tmul']
  rw [smul_comm]

theorem part_le_comap {n : ℕ} (s : Fin n → sec T.L.sheaf ⊤) (j : Fin n) (k : ℕ) :
    part s j.val k ≤ (part s j.val (k+1)).comap (times (s j) k) := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    simp only [part]
    refine iSup_le fun i => iSup_le fun hi => ?_
    rintro _ ⟨u,rfl⟩
    rw [Submodule.mem_comap,times_comm]
    exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi (LinearMap.mem_range_self _ _))

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.times_comm
#print axioms KT3.CI.DP.Hilbert.part_le_comap
