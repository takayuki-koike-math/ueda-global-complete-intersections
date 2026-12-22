import DPKPRestriction
import DPKPCurveDifference
import DPKPDifference
import DPKPHighCut
import DPKPScale

/-! # §2.2. Computing the needed Euler difference by smooth high powers -/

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
    [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- We need the top difference for the original polarization even if its
linear system has base points. Only the two auxiliary powers use Bertini. -/
theorem leading {n : ℕ} (b : T.A.Pure (n+1))
    (g : T.L.data.Metric) (hg : g.IsPositive) (t : ℤ) :
    back (n+1) (chiPower T (n+1)) t = Degree.top (S := T) b := by
  induction n generalizing T t with
  | zero => exact curve_step (T := T) b t
  | succ n ih =>
    obtain ⟨k₀,hk⟩ := high_cut (T := T) b g hg
    have step (k : ℕ) (hl : k₀ < k) (u : ℤ) :
        back (n+1) (fun z => chiPower T (n+2) z - chiPower T (n+2) (z-k)) u =
          (k : ℂ) * Degree.top (S := T) b := by
      obtain ⟨S,C,h₂,hc,hs,hconn⟩ := hk k hl.le
      let f := ResidueStalks.immersion C.closed
      let L := T.L.data.pullObject f.regular
      have he : C.i = Atlas.morphism f.regular := Atlas.unique f.regular (fun _ => rfl)
      have hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L := by
        rw [he]
        exact Adjunction.pull_class T.L f.regular
      obtain ⟨v⟩ := (Line.eq_iff L L).mp rfl
      have hv := MetricTransfer.positive f v g hg
      rw [funext (power_difference (T := T) C L hL)]
      exact (ih (T := ⟨S.X,S.A,L⟩) C.small _ hv u).trans
        (top_restrict (T := T) C (by omega) L hL)
    exact back_high (k := k₀+1) (step _ (by omega)) (step _ (by omega)) t

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.leading
