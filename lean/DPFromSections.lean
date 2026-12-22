import DPFromDownstairs
import DPKahler
import DPLower

/-! # Arbitrary top presentation and construction of all the Kähler metrics -/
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

namespace KT3.CI.DP
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal

open PointBlowup

namespace Down

variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))

attribute [local instance] CurveIndex.carrierCompact

variable [∀ j, T2Space (V j).X] [∀ j, CompactSpace (V j).X]
    [SecondCountableTopology (V 0).X] [ConnectedSpace (V 0).X]
    [ConnectedSpace (V (Fin.last (r+1))).X]
    (b : ∀ j, (V j).A.Pure (j.val+1))
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power (V (Fin.last (r+1))).L m))
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)
    (hd : algebraicDegree (b 0) (Line.cl (V 0).L) = 1)
    (q : (V 0).X) (c : Charts V cuts q)

abbrev CenterAt := Center (V (Fin.last (r+1))).A ((curve V cuts).val.base q) (r+1)

def prescribe (d : CenterAt V cuts q) : Charts V cuts q :=
  Function.update (charts V cuts q b) r (fun _ => d)

omit [∀ j, T2Space (V j).X] [∀ j, CompactSpace (V j).X]
    [SecondCountableTopology (V 0).X] [ConnectedSpace (V 0).X]
    [ConnectedSpace (V (Fin.last (r+1))).X] in
theorem prescribe_top (d : CenterAt V cuts q) :
    top V cuts q (prescribe V cuts b q d) = d := by
  unfold top prescribe
  rw [Function.update_self]

include hm hp in
omit [SecondCountableTopology (V 0).X]
    [ConnectedSpace (V 0).X] [ConnectedSpace (V (Fin.last (r+1))).X] in
theorem metrics :
    KahlerAbove V cuts b q c := by
  obtain ⟨a,ha⟩ := positive_of_veryAmple_power (V (Fin.last (r+1))).L hm hp
  intro k hk
  let j := Fin.succ (⟨k,hk⟩ : Fin (r+1))
  obtain ⟨h,hpos⟩ := descend_positive V cuts a ha j
  obtain ⟨g,hg⟩ := kahler_of_positive (b j) (V j).L h hpos
  exact Blow.point_kahler (c k hk) g hg

include hm hp he hd in
theorem from_sections (P : Sections V cuts) (d : CenterAt V cuts q) :
    ∃ g : (inverseCanonical (d.pure (b (Fin.last (r+1))))).data.Metric,
      ∀ x, (centralCurvature g (d.pure (b (Fin.last (r+1)))) x).PosSemidef := by
  have bx : (V (Fin.last (r+1))).A.Pure (1+(r+1)) := by
    rw [Nat.add_comm 1 (r+1)]
    exact b _
  obtain ⟨tr,hz⟩ := P.result bx
  let a := prescribe V cuts b q d
  have hh := from_downstairs V cuts b hm hp he hd q a (metrics V cuts b hm hp q a) bx tr hz
  rw [show top V cuts q a = d from prescribe_top V cuts b q d] at hh
  exact hh (d.pure (b (Fin.last (r+1))))

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.prescribe_top
#print axioms KT3.CI.DP.Down.metrics
#print axioms KT3.CI.DP.Down.from_sections
