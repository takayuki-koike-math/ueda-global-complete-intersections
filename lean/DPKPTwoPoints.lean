import DPKPParts
import DPKPProduct
import DPKPBase

/-! # §2.1. Separating two putative base points by a high power -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding Down.Bertini

variable {T : Stage} {n : ℕ} (s : Fin n → sec T.L.sheaf ⊤) (k : ℕ)

private theorem part_vanishes_at_base {p : T.X} (hp : Base T p)
    {U : Opens T.X} (e : (Line.power T.L (k+1)).data.Frame U) (hu : p ∈ U) :
    part s n (k+1) ≤ LinearMap.ker (evalFrame (Line.power T.L (k+1)) e p) := by
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank p
  rw [part]
  refine iSup_le fun i => iSup_le fun _ => ?_
  rintro _ ⟨u,rfl⟩
  obtain ⟨f,_,hf⟩ := times_local (s i) k u a hw e hu
  rw [LinearMap.mem_ker, hf.self_of_nhds, hp (s i) W a hw, zero_mul]

variable [T2Space T.X] [CompactSpace T.X]

/-- Evaluation at two distinct base points would give a surjection
from the one-dimensional quotient of the degree `k+1` piece onto `ℂ × ℂ`. -/
theorem base_unique (hd : quotientDim s n (k+1) = 1)
    (h : Interpolates (Line.power T.L (k+1))) {p q : T.X}
    (hp : Base T p) (hq : Base T q) : p = q := by
  by_contra hn
  let L := Line.power T.L (k+1)
  let _ := finite_global L
  obtain ⟨i,hi⟩ := L.data.cover p
  obtain ⟨j,hj⟩ := L.data.cover q
  let e := L.data.localFrame i
  let f := L.data.localFrame j
  let F := (evalFrame L e p).prod (evalFrame L f q)
  refine pair_test (part s n (k+1)) hd F ?_ ?_
  · intro w
    obtain ⟨u,hu⟩ := h.pair hn e f hi hj w
    refine ⟨L.data.fromSheaf ⊤ u,?_⟩
    change (evalFrame L e p (L.data.fromSheaf ⊤ u),evalFrame L f q (L.data.fromSheaf ⊤ u)) = w
    rw [eval_section, eval_section, ← value_eq L e hi, ← value_eq L f hj]
    exact hu
  · intro u hu
    exact LinearMap.mem_ker.mpr (Prod.ext
      (LinearMap.mem_ker.mp (part_vanishes_at_base s k hp e hi hu))
      (LinearMap.mem_ker.mp (part_vanishes_at_base s k hq f hj hu)))

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.base_unique
