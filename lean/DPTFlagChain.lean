import DPTAux
import DPTViewStep
import DPTViewRegular
import DPTViewDivision

/-! # §2.1. An auxiliary regular sequence from the smooth high-power flag -/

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

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent Down.Bertini

variable {T : Stage}
variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- Lift the equations along the flag while keeping the degree fixed.
On the curve, a second section avoids the finite reduced first cut. -/
theorem chain_view {X : Type} {B : Series X} {i : T.X → X} {m n : ℕ}
    (b : T.A.Pure (n+1)) (g : T.L.data.Metric) (hg : g.IsPositive)
    (hz : MiddleZero T (n+1)) (hm : 0 < m)
    (hf : ∀ y : T.X, ∃ u : Rk T m, encode T m u y ≠ 0)
    (v : View B T i) : Chain B m (n+2) (van B i) := by
  induction n generalizing T with
  | zero =>
    obtain ⟨S,C,h₂,hc,hs,u,hu⟩ := aux_points b hf
    obtain ⟨p,hp,hz',hr⟩ := v.lift_cut C
    refine ⟨p,hp,hr,?_⟩
    rw [v.division C g hg hp hz' hr]
    obtain ⟨f,hf',ef⟩ := v m
    obtain ⟨q,rfl⟩ := hf' u
    refine ⟨q.val,q.property,?_,True.intro⟩
    intro k w hw he
    refine mem_van.mpr ⟨hw,fun y => ?_⟩
    have hn := mt (ef q (C.i.val.base y)).mpr (hu y)
    exact (mul_eq_zero.mp ((mem_van.mp he).2 y)).resolve_left hn
  | succ n ih =>
    obtain ⟨S,C,h₂,hc,hs,hn⟩ := aux_cut b g hg hm hf
    obtain ⟨p,hp,hz',hr⟩ := v.lift_cut C
    refine ⟨p,hp,hr,?_⟩
    rw [v.division C g hg hp hz' hr]
    let f := ResidueStalks.immersion C.closed
    let L := T.L.data.pullObject f.regular
    have e : C.i = Atlas.morphism f.regular := Atlas.unique f.regular (fun _ => rfl)
    have hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L := by
      rw [e]
      exact Adjunction.pull_class T.L f.regular
    obtain ⟨w⟩ := (Line.eq_iff L L).mp rfl
    have hw := MetricTransfer.positive f w g hg
    obtain ⟨v',hf'⟩ := v.step C L hL hz hf
    exact ih (T := ⟨S.X,S.A,L⟩) C.small _ hw (middle_flag (T := T) C L hL hz) hf' v'

/-- On the original manifold, Kodaira interpolation supplies generation
for every sufficiently high power. The index identity gives the middle
cohomology vanishing needed on the flag. -/
theorem high_chain {r : ℕ} (b : T.A.Pure (r+2)) (g : T.L.data.Metric)
    (hg : g.IsPositive) (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L) :
    ∀ᶠ m in atTop, Chain (system T) m (r+3) ⊥ := by
  obtain ⟨d,hd⟩ := formula_191 T.L g hg
  filter_upwards [eventually_ge_atTop (d+1)] with m hm
  have hf := basefree_of_interpolates (T := T) (hd m (by omega))
  rw [← van_id]
  exact chain_view (n := r+1) b g hg (middle_top b g hg he) (by omega) hf (view_id T)

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.chain_view
#print axioms KT3.CI.DP.Hilbert.Third.high_chain
