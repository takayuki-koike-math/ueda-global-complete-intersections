import DPKPEllipticMass

/-! # §2.2. A degree-one section generates the ideal of its point in local frames -/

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
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

variable {T : Stage} [T2Space T.X] [SecondCountableTopology T.X]
    [CompactSpace T.X] [ConnectedSpace T.X] (b : T.A.Pure 1)

open AnalyticGeometry
open QuotientCoherence (germAt)

theorem point_ideal_of_mass (J : Cartier.Divisor T.A.object)
    (he : Cartier.Effective J) (hd : algebraicDegree b (pic J) = 1) :
    ∃ p : T.X, ideal he = vanishing T.A.object {p} := by
  have hj : algebraicDegree b (lineOf T.A.manifold (toWeil T.A.manifold J)) = 1 := by
    change algebraicDegree b (pic (ofWeil T.A.manifold (toWeil T.A.manifold J))) = 1
    rw [ofWeil_toWeil,hd]
  obtain ⟨p,hp⟩ := mass_one_single b _ ((effective_compare T.A.manifold J).mp he) hj
  have e : J = pointDivisor T.A.manifold (T.A.pure_iff.mpr b) p := by
    rw [← ofWeil_toWeil T.A.manifold J,hp,← point_order,ofWeil_toWeil]
  refine ⟨p,?_⟩
  subst J
  exact ideal_point T.A.manifold (T.A.pure_iff.mpr b) p

private theorem section_at_point {R : LocRingSpC} [PreconnectedSpace R.space]
    (h : IsComplexManifold R) {M : Mod R} (c : Framing M)
    (s : sec M ⊤) (hs : s ≠ 0) (x : R.space) :
    ∃ (W : Opens R.space) (a : Frame M W) (hx : x ∈ W),
      Ideal.span {germAt R hx (val a le_rfl (resM le_top s))} =
      (ideal (Section.effective c s h hs)).atPoint x := by
  let i := (Section.covers (R := R) c x).choose
  refine ⟨c.family i,c.frame i,(Section.covers (R := R) c x).choose_spec,?_⟩
  exact (Resolution.span_family (Section.regular c s h hs) x).symm

theorem elliptic_span (hd : algebraicDegree b (Line.cl T.L) = 1)
    (s : sec T.L.sheaf ⊤) (hs : s ≠ 0) :
    ∃ p : T.X, ∀ x : T.X, ∃ (W : Opens T.X) (a : Frame T.L.sheaf W) (hx : x ∈ W),
      Ideal.span {germAt T.A.object hx (val a le_rfl (resM le_top s))} = T.A.idealStalk {p} x := by
  let _ : PreconnectedSpace T.A.object.space := inferInstanceAs (PreconnectedSpace T.X)
  obtain ⟨c⟩ := (Framing.frames_iff (M := T.L.sheaf)).mpr T.L.rank
  let J := Section.divisor (R := T.A.object) c s T.A.manifold hs
  have he : Cartier.Effective J := Section.effective (R := T.A.object) c s T.A.manifold hs
  obtain ⟨p,hi⟩ := point_ideal_of_mass b J he
    ((congrArg (algebraicDegree b) (Section.picard (R := T.A.object) c s T.A.manifold hs T.L.rank)).trans hd)
  refine ⟨p,fun x => ?_⟩
  have eq := section_at_point T.A.manifold c s hs x
  rw [hi,atlas_vanishing] at eq
  exact eq

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.point_ideal_of_mass
#print axioms KT3.CI.DP.Down.Bertini.elliptic_span
