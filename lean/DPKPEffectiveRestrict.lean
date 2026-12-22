import DPKPEffectiveTrace

/-! # §2.1. Preserving both effective summands on an auxiliary hyperplane section -/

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

variable {S T : Stage}

private theorem trivial_vanish [CompactSpace S.X] [ConnectedSpace S.X]
    (s : sec (Line.trivial S.A).sheaf ⊤) (q : S.X)
    (hz : DP.ev (Line.trivial S.A) s q = 0) : s = 0 := by
  let M := Line.trivial S.A
  let a : Frame M.sheaf ⊤ := CLPT.BundleFrame.move (ProductBundle.lineIso S.A) (Iso.refl _)
  let z : (⊤ : Opens S.X) := ⟨q,True.intro⟩
  have hv := not_ne_iff.mp (mt (DP.ev_ne s a z.property).mpr (not_ne_iff.mpr hz))
  rw [components_val _ a le_rfl z 0] at hv
  change S.A.object.value z (val a le_rfl (resM le_rfl s)) = 0 at hv
  rw [Framing.resM_id] at hv
  obtain ⟨c,hc⟩ := KT3.IdealSequence.scalar (A := S.A) (val a le_rfl s)
  rw [← hc] at hv
  have he : c = 0 := by
    rw [← constants_top S.A.object.space S.A.object.scalar c,S.A.object.value_const] at hv
    exact hv
  apply (Framing.coord a le_rfl).injective
  change val a le_rfl s = val a le_rfl 0
  rw [← hc,he,map_zero,map_zero]

private theorem trace_nontrivial [CompactSpace S.X] [ConnectedSpace S.X]
    {i : S.A.object ⟶ T.A.object}
    (L : HolBundle.Object T.A 1) (s : sec L.sheaf ⊤)
    (hs : (Divisor.restrict i L.sheaf).val.app (op ⊤) s ≠ 0)
    (q : S.X) (hz : DP.ev L s (i.val.base q) = 0) :
    Intersection.restrictLine i (Line.cl L) ≠ 0 := by
  intro ht
  let M := Line.trivial S.A
  have he : Nonempty (FlatIdeal.pull i L.sheaf ≅ M.sheaf) := by
    apply (class_eq_iff (FramePullback.invertible (ringed i) L.rank) M.rank).mp
    exact (Intersection.restrict_apply i L.rank).symm.trans (ht.trans (Line.zero S.A).symm)
  let e := (Modules.direct i.val.toShHom).mapIso he.some
  let f := Divisor.restrict i L.sheaf ≫ e.hom
  have hh := trivial_vanish (S := S) (f.val.app (op ⊤) s) q
    (DP.restrict_zero (L := L) (N := M) f s q hz)
  apply hs
  have heq : ((Divisor.restrict i L.sheaf ≫ e.hom) ≫ e.inv).val.app (op ⊤) s = 0 :=
    (congrArg (e.inv.val.app (op ⊤)) hh).trans (map_zero _)
  rwa [Category.assoc,Iso.hom_inv_id,Category.comp_id] at heq

private theorem trace_section_pos [T2Space S.X] [CompactSpace S.X]
    {i : S.A.object ⟶ T.A.object} (L : HolBundle.Object T.A 1) (s : sec L.sheaf ⊤)
    (hs : (Divisor.restrict i L.sheaf).val.app (op ⊤) s ≠ 0) :
    0 < hZero S.A.object (Intersection.restrictLine i (Line.cl L)) := by
  change 0 < hZero S.A.object (Intersection.restrictLine i (lineClass L.sheaf L.rank))
  rw [Intersection.restrict_apply]
  exact Nat.pos_of_ne_zero fun h => hs (kernel_empty (T := S)
    (FramePullback.invertible (ringed i) L.rank) h _)

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- A point of the zero divisor of the first section can be chosen before
the cut. Its presence prevents that summand from becoming trivial. -/
theorem choose_restriction (g : T.L.data.Metric) (hg : g.IsPositive)
    (D E : Picard.Classes T.A.object) (he : D + E = Line.cl T.L)
    (hd : 0 < hZero T.A.object D) (hf : 0 < hZero T.A.object E) (hD : D ≠ 0) :
    ∃ p : T.X, ∀ {S : Stage} [T2Space S.X] [CompactSpace S.X]
      [SecondCountableTopology S.X] [ConnectedSpace S.X] {k n : ℕ}
      (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) (n+1)),
        2 ≤ k → (∃ q : S.X, C.i.val.base q = p) →
        0 < hZero S.A.object (Intersection.restrictLine C.i D) ∧
        0 < hZero S.A.object (Intersection.restrictLine C.i E) ∧
        Intersection.restrictLine C.i D ≠ 0 := by
  obtain ⟨L,rfl⟩ := effective_rep (T := T) D
  obtain ⟨M,rfl⟩ := effective_rep (T := T) E
  obtain ⟨s,hs⟩ := effective_section (T := T) L hd
  obtain ⟨t,ht⟩ := effective_section (T := T) M hf
  obtain ⟨p,hp⟩ := effective_point (T := T) L s hD
  refine ⟨p,?_⟩
  intro S _ _ _ _ k n C hk hq
  obtain ⟨q,hq⟩ := hq
  have hr := effective_trace (T := T) C hk g hg L (Line.cl M) he hf s hs
  have hr' := effective_trace (T := T) C hk g hg M (Line.cl L) ((add_comm _ _).trans he) hd t ht
  exact ⟨trace_section_pos (T := T) (S := S) (i := C.i) L s hr,
    trace_section_pos (T := T) (S := S) (i := C.i) M t hr',
    trace_nontrivial (T := T) (S := S) (i := C.i) L s hr q (hq.symm ▸ hp)⟩

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.choose_restriction
