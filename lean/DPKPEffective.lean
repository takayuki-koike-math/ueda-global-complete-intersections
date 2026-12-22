import DPKPEffectiveTrace
import DPKPEffectiveDegree

/-! # §2.1. Intersections of the two effective parts of the polarization with an auxiliary curve -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open KodairaEmbedding HolBundle.Presentation

variable {T S : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- Restricting either effective summand to a smooth connected member of
a multiple of the polarization of order at least two gives nonnegative degree. -/
theorem restrict_nonneg [T2Space S.X] [CompactSpace S.X]
    [SecondCountableTopology S.X] [ConnectedSpace S.X] {k : ℕ}
    (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) 1) (hk : 2 ≤ k)
    (g : T.L.data.Metric) (hg : g.IsPositive)
    (D E : Picard.Classes T.A.object) (he : D + E = Line.cl T.L)
    (hd : 0 < hZero T.A.object D) (hf : 0 < hZero T.A.object E) :
    0 ≤ algebraicDegree C.small (Intersection.restrictLine C.i D) := by
  obtain ⟨L,rfl⟩ := effective_rep (T := T) D
  obtain ⟨s,hs⟩ := effective_section (T := T) L hd
  have hr := effective_trace (T := T) C hk g hg L E he hf s hs
  by_contra! hn
  have hz := trace_degree_zero (i := C.i) (T := T) C.small L s hr hn.le
  rw [hz,map_zero] at hn
  exact lt_irrefl _ hn

/-- Choose the zero on the original surface before taking the auxiliary
curve. The restricted section stays nonzero and vanishes at a point of
any such curve passing through the chosen zero. -/
theorem choose_point (g : T.L.data.Metric) (hg : g.IsPositive)
    (D E : Picard.Classes T.A.object) (he : D + E = Line.cl T.L)
    (hd : 0 < hZero T.A.object D) (hf : 0 < hZero T.A.object E) (hD : D ≠ 0) :
    ∃ p : T.X, ∀ {S : Stage} [T2Space S.X] [CompactSpace S.X]
      [SecondCountableTopology S.X] [ConnectedSpace S.X] {k : ℕ}
      (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) 1),
        2 ≤ k → (∃ q : S.X, C.i.val.base q = p) →
        0 < algebraicDegree C.small (Intersection.restrictLine C.i D) := by
  obtain ⟨L,rfl⟩ := effective_rep (T := T) D
  obtain ⟨s,hs⟩ := effective_section (T := T) L hd
  obtain ⟨p,hp⟩ := effective_point (T := T) L s hD
  refine ⟨p,?_⟩
  intro S _ _ _ _ k C hk hq
  obtain ⟨q,hq⟩ := hq
  have hr := effective_trace (T := T) C hk g hg L E he hf s hs
  exact trace_degree_pos (i := C.i) (T := T) C.small L s hr q (hq.symm ▸ hp)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.restrict_nonneg
#print axioms KT3.CI.DP.Hilbert.choose_point
