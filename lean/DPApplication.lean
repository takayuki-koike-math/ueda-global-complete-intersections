import DPFlagPicard
import DPFlagClosed
import DPFlagElliptic
import DPVanishingElliptic
import DPEllipticData
import DPEllipticDegree
import SemiTensor

/-! # Section 5. Both orders of the restricted line and the anticanonical metric -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

open AnalyticGeometry KodairaEmbedding
attribute [local instance] OrderedCech.has_ext

namespace KT3.CI.DP.Flag
noncomputable section

variable {r : ℕ} (F : Flag (r+1))
    [T2Space (F.level 0).X] [SecondCountableTopology (F.level 0).X]
    [CompactSpace (F.level 0).X] [ConnectedSpace (F.level 0).X]
    [T2Space (F.level (r+1)).X] [SecondCountableTopology (F.level (r+1)).X]
    [CompactSpace (F.level (r+1)).X] [ConnectedSpace (F.level (r+1)).X]
    (b : (F.level 0).A.Pure 1)
    (bx : (F.level (r+1)).A.Pure (1+(r+1)))
    {s : Fin (r+1) → sec (F.level (r+1)).L.sheaf ⊤}
    (hc : F.Compatible)
    (tr : IsTransverse F.curve bx s)
    (hz : NoOtherZeros F.curve s)
    (hg : CurveIndex.genus (F.level 0).A = 1)
    (hd : CurveIndex.algebraicDegree b (Line.cl (F.level 0).L) = 0)
    (D : ∀ k, k < r+1 → BlowupInput (F.level (k+1)) (k+2))

include b hc tr hz hg hd D

omit [ConnectedSpace (F.level (r+1)).X] in
theorem both_orders : InfiniteType F.curve s := by
  have hf := degree_zero_flat b (F.level 0).L hd
  have hK := elliptic_canonical b hg
  by_cases hn : ∀ m : ℕ, 0 < m → m • Line.cl (F.level 0).L ≠ 0
  · exact infinite_elliptic F.curve_closed bx b (F.level (r+1)).L.rank s
      (F.restriction_flat hc hf) tr hK (F.non_torsion hc hn)
  push Not at hn
  obtain ⟨m,hm,he⟩ := hn
  have hp := Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he) hm
  exact (F.torsion_of_order b hK hf D rfl hp tr hz).2.2.2

/-- The conclusion of the application, starting at the flag of strict
transforms and the two geometric line identities of Section 2. -/
theorem metric_of_flag (gx : Fundamental.Metric bx) (hk : gx.Kahler)
    (hcK : Line.cl (inverseCanonical bx) = Line.cl (Line.power (F.level (r+1)).L (r+1))) :
    ∃ h : (inverseCanonical bx).data.Metric,
      Semi.Nonnegative bx (inverseCanonical bx) h ∧ Semi.FlatBy bx F.curve (inverseCanonical bx) h := by
  let L := (F.level (r+1)).L
  have hi := F.both_orders b bx hc tr hz hg hd D
  have hf := F.restriction_flat hc (degree_zero_flat b (F.level 0).L hd)
  obtain ⟨h,hn,h0⟩ := semipositive_in b tr F.curve_closed L.rank hz hf hi gx hk L (Iso.refl _)
  obtain ⟨h',hn',h0',_⟩ := Semi.power_to h bx (r+1)
    ((Line.eq_iff _ _).mp hcK.symm) hn h0
  exact ⟨h',hn',h0'⟩

end
end KT3.CI.DP.Flag
#print axioms KT3.CI.DP.Flag.both_orders
#print axioms KT3.CI.DP.Flag.metric_of_flag
