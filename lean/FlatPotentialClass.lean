import CLPTAtlas
import NormalPicardValues

/-! # Lemma 2.2. Flat frames on the given line and the class of the potential

The real potentials use turns, with factor −2πi. The inverse of the
holomorphic frame ratio is the multiplier in the exponential formula.
-/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry.Potentials.FlatLines
open KT3.LaurentFamily
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Deformation
noncomputable section

variable {X : TopCat.{0}} {A : Atlas X} {J : Type} {W : J → Opens X}
    (L : HolBundle.Object A 1) (cov : iSup W = ⊤) (P : Potential W)

/-- Holomorphic local frames with the transition law of the real potentials. -/
def HasFrames : Prop :=
  ∃ f : ∀ j, Frame L.sheaf (W j), ∀ j k x, x ∈ W j → x ∈ W k →
    Complex.exp (HodgeGauge.factor * (P.p j x : ℂ)) * (ratio (f j) (f k) x)⁻¹ =
      Complex.exp (HodgeGauge.factor * (P.p k x : ℂ))

private theorem phase_iff {j k : J} {x : X} (hj : x ∈ W j) (hk : x ∈ W k) (r : ℂ) :
    Complex.exp (HodgeGauge.factor * (P.p j x : ℂ)) * r⁻¹ =
      Complex.exp (HodgeGauge.factor * (P.p k x : ℂ)) ↔
    r = transition (turnEdges P.edge) j k x := by
  rw [transition, turnEdges_value P.edge hj hk, P.value _ _ _ hj hk]
  have ht := HodgeGauge.parallel_frame_turn (P.p j x) (P.p k x) rfl rfl
  rw [← inv_inj, mul_inv_rev, inv_inv, ← Complex.exp_neg, ← Complex.exp_neg, ← ht]
  exact mul_left_inj' (Complex.exp_ne_zero _)

theorem has_frames_iff :
    HasFrames L P ↔ sheafI A.object (onClass X turn (Cech.classOf cov P.edge P.closed)) =
      Line.cl L := by
  have cl := turnEdges_closed P.closed
  have hc : onClass X turn (Cech.classOf cov P.edge P.closed) =
      Cech.classOf cov (turnEdges P.edge) cl := by
    rw [change_class]
    rfl
  rw [hc]
  constructor
  · rintro ⟨f,hf⟩
    have h : UedaEstimate.Bundle.Presents (R := A.object) f cov (turnEdges P.edge) := by
      apply LinePull.presents_of_coeff
      intro t z
      exact (ratio_on (T := meet W t) (f (t 0)) (f (t 1))
        (fun _ hx => hx 0) (fun _ hx => hx 1) z).symm.trans
        ((phase_iff P (j := t 0) (k := t 1) (x := z.val) (z.property 0) (z.property 1) _).mp
          (hf _ _ _ (z.property 0) (z.property 1)))
    exact UedaEstimate.Bundle.presentation_picard (R := A.object) f cov h L.rank
  · intro h
    let f := FlatPicard.frames L cov cl h
    refine ⟨f,?_⟩
    intro j k x hj hk
    apply (phase_iff P hj hk _).mpr
    exact (ratio_val (f j) (f k) ⟨x,hj,hk⟩).trans (FlatPicard.factor L cov cl h j k ⟨x,hj,hk⟩)

end
end KT3.CI.Deformation

#print axioms KT3.CI.Deformation.HasFrames
#print axioms KT3.CI.Deformation.has_frames_iff
