import DPKPIndependentRatio
import DPBertiniComplete
import IdealSequence

/-! # §2.1. The first two generators define distinct effective divisors -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding AnalyticGeometry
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

open CurveIndex Down.Bertini

theorem distinct_divisors {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X]
    {r : ℕ} (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    (c : Framing T.L.sheaf)
    (hs : s 0 ≠ 0) (ht : s 1 ≠ 0) :
    letI : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
    Section.divisor (R := T.A.object) c (s 0) T.A.manifold hs ≠
      Section.divisor (R := T.A.object) c (s 1) T.A.manifold ht := by
  let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
  intro he
  obtain ⟨f,hf⟩ := Cancel.global_ratio (R := T.A.object) c (s 0) (s 1) T.A.manifold hs ht he
  obtain ⟨z,hz⟩ := KT3.IdealSequence.scalar (A := T.A) f
  have single (i : Fin (r+2)) (w : ℂ) :
      (∑ j, T.A.object.scalar ((Pi.single i w : H (r+2)) j) • s j) =
        T.A.object.scalar w • s i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Pi.single_eq_same]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero,zero_smul]
  have h₀ : s 1 = ∑ j, T.A.object.scalar ((Pi.single 0 z : H (r+2)) j) • s j := by
    rw [single,hz,hf]
  have h₁ : s 1 = ∑ j, T.A.object.scalar ((Pi.single 1 1 : H (r+2)) j) • s j := by
    rw [single,map_one,one_smul]
  have h := congrFun ((hc (s 1)).unique h₀ h₁) 1
  rw [Pi.single_eq_of_ne (by simp : (1 : Fin (r+2)) ≠ 0),Pi.single_eq_same] at h
  exact zero_ne_one h

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.distinct_divisors
