import DPKPEffectiveProduct

/-! # §2.1. The kernel of restriction to a high multiple of the polarization -/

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

open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence CLPT

variable {T S : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X]

omit [SecondCountableTopology T.X] [ConnectedSpace T.X] in
theorem kernel_empty {M : Serre.Coefficients T.A} (hM : Modules.Invertible M)
    (hz : hZero T.A.object (lineClass M hM) = 0) (s : sec M ⊤) : s = 0 := by
  let L := Gluing.ofModule (A := T.A) hM
  let e : M ≅ L.sheaf := Gluing.sectionIso (A := T.A) hM
  have he : lineClass M hM = Line.cl L := (class_eq_iff hM L.rank).mpr ⟨e⟩
  rw [he,sections_dimension] at hz
  let _ := finite_global L
  have h₀ : Subsingleton (Global L) := Module.finrank_zero_iff.mp hz
  have hs : e.hom.val.app (op ⊤) s = 0 :=
    (L.data.fromSheaf ⊤).injective (h₀.elim _ _)
  have ha : (e.hom ≫ e.inv).val.app (op ⊤) s = 0 :=
    (congrArg (e.inv.val.app (op ⊤)) hs).trans (map_zero _)
  rw [Iso.hom_inv_id] at ha
  exact ha

theorem effective_negative {n : ℕ} (b : T.A.Pure (n+2)) {k : ℕ} (hk : 2 ≤ k)
    (g : T.L.data.Metric) (hg : g.IsPositive)
    (D E : Picard.Classes T.A.object) (he : D + E = Line.cl T.L)
    (hf : 0 < hZero T.A.object E) :
    hZero T.A.object (Sub.sub D (Line.cl (Line.power T.L k))) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  by_contra hn
  have hp := hZero_add _ E (Nat.pos_of_ne_zero hn) hf
  have eq : Sub.sub D (Line.cl (Line.power T.L (j+2))) + E = -((j+1) • Line.cl T.L) := by
    rw [Line.power_class,show j+2=(j+1)+1 by rfl,succ_nsmul]
    change D - ((j+1) • (show Picard.Classes T.A.object from Line.cl T.L) +
      (show Picard.Classes T.A.object from Line.cl T.L)) + E =
      -((j+1) • (show Picard.Classes T.A.object from Line.cl T.L))
    rw [← he]
    have aux {G : Type 1} [AddCommGroup G] (a b c : G) : a - (c + (a+b)) + b = -c := by abel
    exact aux D E ((j+1) • (D + E))
  rw [eq] at hp
  have hz (P : Picard.Classes T.A.object) : h T.A 0 P = hZero T.A.object P := by
    refine Quotient.inductionOn P ?_
    rintro ⟨M,m⟩
    exact (hZero_group (A := T.A) m).symm
  rw [← hz,negative b T.L g hg (by omega)] at hp
  exact (lt_irrefl _ hp)

theorem effective_trace {k n : ℕ}
    (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) (n+1)) (hk : 2 ≤ k)
    (g : T.L.data.Metric) (hg : g.IsPositive)
    (L : HolBundle.Object T.A 1) (E : Picard.Classes T.A.object)
    (he : (show Picard.Classes T.A.object from Line.cl L) + E = Line.cl T.L) (hf : 0 < hZero T.A.object E)
    (s : sec L.sheaf ⊤) (hs : s ≠ 0) :
    (Divisor.restrict C.i L.sheaf).val.app (op ⊤) s ≠ 0 := by
  intro h
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl (Line.power T.L k) = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small (Line.power T.L k).rank C.simple C.zeros
  have hK := Framing.invertible_tensor L.rank hI
  have hcl : Sub.sub (Line.cl L) (Line.cl (Line.power T.L k)) =
      lineClass (K L.sheaf (sheaf C.i)) hK := by
    rw [hL]
    refine (sub_neg_eq_add (Line.cl L) _).trans ?_
    exact (Framing.remark_3_104_tensor L.rank hI).symm
  have hz := effective_negative (T := T) C.large hk g hg (Line.cl L) E he hf
  rw [hcl] at hz
  obtain ⟨t,ht⟩ := Divisor.preimage hI L.rank s h
  exact hs (ht.symm.trans ((congrArg ((base hI.finite L.sheaf).val.app (op ⊤))
    (kernel_empty (T := T) hK hz t)).trans (map_zero _)))

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.kernel_empty
#print axioms KT3.CI.DP.Hilbert.effective_negative
#print axioms KT3.CI.DP.Hilbert.effective_trace
