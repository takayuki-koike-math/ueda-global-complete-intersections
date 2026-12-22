import DPKPMember
import DPKPNumbers
import DPKPElliptic
import DPKPCut
import DPPositiveFlag

/-! # §2.1. Reduction of the degree-one base-point assertion to one member -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding CurveIndex
attribute [local instance] CurveIndex.carrierCompact

/-- The remaining existence condition only concerns degree-one del Pezzo
manifolds of dimensions two through `r+2`. A single section must be regular
on the base locus. Smoothness elsewhere is supplied by Bertini. -/
def OneMember (r : ℕ) : Prop :=
  ∀ i ≤ r, ∀ {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] (b : T.A.Pure (i+2)) {m : ℕ},
    0 < m → VeryAmple (Line.power T.L m) →
    -Line.cl (Tangent.canonical b) = (i+1) • Line.cl T.L →
    Degree.top (S := T) b = 1 →
    ∃ t : sec T.L.sheaf ⊤, ∀ p, Base T p → RegularAt b (fun _ : Fin 1 => t) p

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}

private theorem descend_member (h : OneMember r) {n : ℕ} (hn : n ≤ r+1)
    (b : T.A.Pure (n+1)) {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = n • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1) : PointCondition b := by
  induction n generalizing T m with
  | zero =>
    apply point_of_elliptic b
    · exact (genus_one_iff_canonical b).mpr
        (neg_eq_zero.mp (he.trans (zero_smul ℕ _)))
    · rw [Degree.curve] at hd
      exact_mod_cast hd
  | succ n ih =>
    obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
    obtain ⟨s,hc⟩ := Hilbert.system_of_numbers b hm hp he hd
    obtain ⟨S,C,h₂,hcompact,hcount,hconn⟩ := member_cut b s hc
      (h n (Nat.le_of_succ_le_succ hn) b hm hp he hd) g hg
    obtain ⟨a,ha⟩ := anticanonical_positive b T.L g hg he
    refine point_step C (anticanonical_vanish b a ha) ?_
    obtain ⟨u,hu⟩ := C.positive g hg
    obtain ⟨k,hk⟩ := kodaira_forward S.L u hu
    exact ih (T := S) (Nat.le_of_succ_le hn) C.small (Nat.succ_pos k)
      (hk _ (Nat.le_succ _)) (C.index he) ((Degree.step C).symm.trans hd)

/-- The elliptic endpoint gives one simple base point. At each higher
stage adjunction and the degree formula preserve the numerical data, and
Kodaira vanishing makes restriction of sections surjective. -/
theorem point_of_member (b : T.A.Pure (r+2)) {m : ℕ}
    (hm : 0 < m) (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1) (h : OneMember r) : PointCondition b :=
  descend_member h le_rfl b hm hp he hd

end
end KT3.CI.DP.Down.Bertini

#print axioms KT3.CI.DP.Down.Bertini.point_of_member
