import DPKPIncrement
import DPKPPositiveDifference
import DPKPEffectiveRestrict

/-! # A nonzero effective summand has positive integral degree against the polarization -/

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

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]
    [ConnectedSpace T.X]

theorem positive_increment {n : ℕ} (b : T.A.Pure (n+2)) (g : T.L.data.Metric)
    (hg : g.IsPositive) (G D E : Picard.Classes T.A.object) (he : D + E = Line.cl T.L)
    (hd : 0 < hZero T.A.object D) (hf : 0 < hZero T.A.object E) (hD : D ≠ 0) :
    ∃ d : ℤ, 0 < d ∧ ∀ t, back (n+1) (increment T (n+2) G D) t = (d : ℂ) := by
  induction n generalizing T with
  | zero =>
    exact ⟨_,positive_factor b g hg D E he hd hf hD,increment_surface b g hg G D⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := choose_restriction (T := T) g hg D E he hd hf hD
    obtain ⟨j,hj⟩ := through_cut (T := T) b g hg p
    apply positive_difference
    refine ⟨j+2,fun k hk => ?_⟩
    obtain ⟨S,C,h₂,hc,hs,hn,hq⟩ := hj k (by omega)
    obtain ⟨hd',hf',hD'⟩ := hp C (by omega) hq
    let f := ResidueStalks.immersion C.closed
    let L := T.L.data.pullObject f.regular
    have e : C.i = Atlas.morphism f.regular := Atlas.unique f.regular (fun _ => rfl)
    have hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L := by
      rw [e]
      exact Adjunction.pull_class T.L f.regular
    obtain ⟨v⟩ := (Line.eq_iff L L).mp rfl
    have hv := MetricTransfer.positive f v g hg
    have e' : Intersection.restrictLine C.i D + Intersection.restrictLine C.i E = Line.cl L := by
      rw [← map_add,he,hL]
    rw [funext (increment_cut (T := T) C L hL G D)]
    exact ih (T := ⟨S.X,S.A,L⟩) C.small _ hv (Intersection.restrictLine C.i G)
      _ _ e' hd' hf' hD'

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.positive_increment
