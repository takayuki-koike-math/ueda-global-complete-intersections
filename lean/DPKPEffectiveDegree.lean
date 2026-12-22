import DPKPEffectiveSections

/-! # §2.1. A nonzero restricted section with a zero has positive degree -/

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

open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence

variable {S T : Stage} [T2Space S.X] [CompactSpace S.X]
    [SecondCountableTopology S.X] [ConnectedSpace S.X]

theorem trace_degree_zero {i : S.A.object ⟶ T.A.object} (b : S.A.Pure 1)
    (L : HolBundle.Object T.A 1) (s : sec L.sheaf ⊤)
    (hs : (Divisor.restrict i L.sheaf).val.app (op ⊤) s ≠ 0)
    (hd : algebraicDegree b (Intersection.restrictLine i (Line.cl L)) ≤ 0) :
    Intersection.restrictLine i (Line.cl L) = 0 := by
  change algebraicDegree b (Intersection.restrictLine i (lineClass L.sheaf L.rank)) ≤ 0 at hd
  change Intersection.restrictLine i (lineClass L.sheaf L.rank) = 0
  rw [Intersection.restrict_apply] at hd ⊢
  exact CurveIndex.trivial_of_section b (FramePullback.invertible (ringed i) L.rank) hd
    ((Divisor.restrict i L.sheaf).val.app (op ⊤) s) hs

omit [SecondCountableTopology S.X] in
private theorem curve_section_zero (b : S.A.Pure 1) (M : HolBundle.Object S.A 1)
    (hM : Line.cl M = 0) (s : sec M.sheaf ⊤) (q : S.X)
    (hz : DP.ev M s q = 0) : s = 0 := by
  have he : Module.finrank ℂ (Global M) = 1 := by
    rw [← sections_dimension,hM,hZero_trivial b]
  obtain ⟨t,ht⟩ := DP.one_of_trivial ((Line.eq_iff _ _).mp (hM.trans (Line.zero S.A).symm))
  let v := M.data.fromSheaf ⊤ t
  have hv : KodairaEmbedding.ev M q v ≠ 0 := ht q
  have hn : v ≠ 0 := fun hh => hv (by rw [hh,map_zero])
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one he hn (M.data.fromSheaf ⊤ s)
  change KodairaEmbedding.ev M q (M.data.fromSheaf ⊤ s) = 0 at hz
  rw [← hc,map_smul,smul_eq_zero] at hz
  apply (M.data.fromSheaf ⊤).injective
  rw [← hc,hz.resolve_right hv,zero_smul,map_zero]

theorem trace_degree_pos {i : S.A.object ⟶ T.A.object} (b : S.A.Pure 1)
    (L : HolBundle.Object T.A 1) (s : sec L.sheaf ⊤)
    (hs : (Divisor.restrict i L.sheaf).val.app (op ⊤) s ≠ 0)
    (q : S.X) (hz : DP.ev L s (i.val.base q) = 0) :
    0 < algebraicDegree b (Intersection.restrictLine i (Line.cl L)) := by
  by_contra! hd
  have ht := trace_degree_zero (i := i) b L s hs hd
  let M := Line.trivial S.A
  have he : Nonempty (FlatIdeal.pull i L.sheaf ≅ M.sheaf) := by
    apply (class_eq_iff (FramePullback.invertible (ringed i) L.rank) M.rank).mp
    exact (Intersection.restrict_apply i L.rank).symm.trans (ht.trans (Line.zero S.A).symm)
  let e := (Modules.direct i.val.toShHom).mapIso he.some
  let f := Divisor.restrict i L.sheaf ≫ e.hom
  have hh := curve_section_zero b M (Line.zero S.A) (f.val.app (op ⊤) s) q
    (DP.restrict_zero (L := L) (N := M) f s q hz)
  apply hs
  have heq : ((Divisor.restrict i L.sheaf ≫ e.hom) ≫ e.inv).val.app (op ⊤) s = 0 :=
    (congrArg (e.inv.val.app (op ⊤)) hh).trans (map_zero _)
  rwa [Category.assoc,Iso.hom_inv_id,Category.comp_id] at heq

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.trace_degree_zero
#print axioms KT3.CI.DP.Hilbert.trace_degree_pos
