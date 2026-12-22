import DPTMiddle
import DPTProductRestrict

/-! # Surjectivity of restrictions on the high-power flag -/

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

open Filter Set ComplexTangent
open scoped Topology


def MiddleZero (T : Stage) (n : ℕ) : Prop :=
  ∀ (t : ℤ) (q : ℕ), 0 < q → q < n → h T.A q (t • Line.cl T.L) = 0

variable {S T : Stage} [T2Space T.X] [CompactSpace T.X] [T2Space S.X] [CompactSpace S.X]
    {m n q : ℕ}

theorem middle_flag (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n)
    (L : HolBundle.Object S.A 1)
    (hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L)
    (hz : MiddleZero T (n+1)) : MiddleZero ⟨S.X,S.A,L⟩ n := by
  intro t i hi hi'
  have e := middle_restrict (q := i) C (t • Line.cl T.L)
    (hz t i hi (by omega))
  change h T.A (i+1) (Sub.sub (t • Line.cl T.L) (Line.cl (Line.power T.L m))) = 0 → _ at e
  have a := hz (t-m) (i+1) (by omega) (by omega)
  rw [sub_smul,natCast_zsmul] at a
  rw [Line.power_class,map_zsmul,hL] at e
  exact e a

theorem middle_top {r : ℕ} (b : T.A.Pure (r+2)) (g : T.L.data.Metric)
    (hg : g.IsPositive) (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L) :
    MiddleZero T (r+2) := by
  intro t i hi hi'
  cases t with
  | ofNat t =>
    rw [Int.ofNat_eq_natCast,natCast_zsmul]
    have h : t • Line.cl T.L = Line.cl (Tangent.canonical b) + (r+t+1) • Line.cl T.L := by
      rw [show r+t+1 = (r+1)+t by omega,add_smul,← he,← add_assoc,add_neg_cancel,zero_add]
    rw [h]
    exact canonical_positive b T.L g hg hi
  | negSucc k =>
    rw [Int.negSucc_eq,neg_smul,← Nat.cast_succ,natCast_zsmul]
    exact negative b T.L g hg hi'

theorem MiddleZero.shift {T : Stage} (hz : MiddleZero T (n+2)) (m k : ℕ) :
    h T.A 1 (Sub.sub (Line.cl (Line.power T.L k)) (Line.cl (Line.power T.L m))) = 0 := by
  have e := hz ((k : ℤ)-m) 1 (by omega) (by omega)
  rw [sub_smul,natCast_zsmul,natCast_zsmul] at e
  rw [Line.power_class,Line.power_class]
  exact e

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.middle_flag
#print axioms KT3.CI.DP.Hilbert.middle_top
#print axioms KT3.CI.DP.Hilbert.MiddleZero.shift
