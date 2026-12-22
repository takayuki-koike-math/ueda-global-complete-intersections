import DPTProductKernelBound

/-! # §2.1. The dimension bound for sections vanishing on a smooth divisor -/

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

open CurveIndex
variable {T : Stage}

open KT3.CI.DP.Hilbert.Graded
open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence
variable {S : Stage} {m n k : ℕ}

theorem restrict_kernel [CompactSpace T.X]
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n)
    (g : T.L.data.Metric) (hg : g.IsPositive) (k : ℕ) :
    Module.finrank ℂ ↥(along T k C.i.val.base) ≤
      if m ≤ k then Module.finrank ℂ (Rk T (k-m)) else 0 := by
  let _ : T2Space T.X := C.t2
  let _ : SecondCountableTopology T.X := C.countable
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl (Line.power T.L m) = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small (Line.power T.L m).rank C.simple C.zeros
  have hK := Framing.invertible_tensor (Line.power T.L k).rank hI
  have hcl : Sub.sub (Line.cl (Line.power T.L k)) (Line.cl (Line.power T.L m)) =
      lineClass (CLPT.K (T.M k) (sheaf C.i)) hK := by
    rw [hL]
    refine (sub_neg_eq_add (Line.cl (Line.power T.L k)) _).trans ?_
    exact (Framing.remark_3_104_tensor (Line.power T.L k).rank hI).symm
  refine (along_bound (T := T) (S := S) C.i hI k).trans ?_
  rw [← hcl,Line.power_class,Line.power_class]
  split
  next hk =>
    have eq : Sub.sub (k • Line.cl T.L) (m • Line.cl T.L) = Line.cl (Line.power T.L (k-m)) := by
      rw [Line.power_class,← Nat.sub_add_cancel hk,add_smul,Nat.add_sub_cancel]
      exact add_sub_cancel_right _ _
    rw [eq,h_global]
  next hk =>
    obtain ⟨j,hj⟩ : ∃ j : ℕ, m = k+(j+1) := ⟨m-k-1,by omega⟩
    have eq : Sub.sub (k • Line.cl T.L) (m • Line.cl T.L) = -((j+1) • Line.cl T.L) := by
      rw [hj,add_smul]
      change k • Line.cl T.L - (k • Line.cl T.L + (j+1) • Line.cl T.L) = _
      abel
    rw [eq]
    exact (negative (A := T.A) (k := j) C.large T.L g hg (Nat.succ_pos n)).le

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.restrict_kernel
