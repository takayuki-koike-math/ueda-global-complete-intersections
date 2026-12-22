import DPKPEllipticIdeal
import DPKPEllipticRank

/-! # §2.2. Kuznetsov–Prokhorov 2.2(ii), the degree-one elliptic curve at the end of the flag -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

variable {T : Stage} [T2Space T.X] [SecondCountableTopology T.X]
    [CompactSpace T.X] [ConnectedSpace T.X] (b : T.A.Pure 1)

/-- In degree one the full linear system of the elliptic curve has one base
point. Every nonzero section cuts it with multiplicity one. -/
theorem point_of_elliptic (hg : genus T.A = 1) (hd : algebraicDegree b (Line.cl T.L) = 1) :
    PointCondition b := by
  obtain ⟨s,hs⟩ := elliptic_sections b hg hd
  have h0 : s 0 ≠ 0 := by
    have h := hs.nonzero (show (1 : H 1) ≠ 0 from one_ne_zero)
    simpa using h
  obtain ⟨p,hp⟩ := elliptic_span b hd (s 0) h0
  have hbase (x : T.X) : Base T x ↔ x = p := by
    obtain ⟨W,a,hx,e⟩ := hp x
    have hz : x ∈ Strict.zeroSet s 0 ↔ x = p :=
      (Strict.zero_iff s a hx 0).trans
        (elliptic_zero_iff hx (val a le_rfl (resM le_top (s 0))) e)
    rw [hs.base_iff]
    refine ⟨fun h => hz.mp (h 0), fun h j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact hz.mpr h
  refine ⟨p,hbase,?_⟩
  intro u hu
  obtain ⟨q,hq⟩ := elliptic_span b hd u hu
  obtain ⟨W,a,hp',e⟩ := hq p
  have hpq : p = q := (elliptic_zero_iff hp' (val a le_rfl (resM le_top u)) e).mp
    ((hbase p).mpr rfl u W a hp')
  subst q
  exact ⟨W,a,hp',elliptic_rank b a hp' u e⟩

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.point_of_elliptic
