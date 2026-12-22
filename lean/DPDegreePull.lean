import DPDegreePullClass
import DPDegreeTrace

/-! # §5. The pullback of the curvature product is the product of pullbacks -/
open CategoryTheory Set Function Filter TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open AnalyticGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Degree
noncomputable section

open Bidegree Bidegree.WithFrame
open HolBundle.Presentation
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open Bidegree.WithFrame.Connection CurrentDR CurrentDR.Pairing ChernProduct

open CurveMass
variable {S T : Stage} {n : ℕ} (C : Cut S T n)
    [T2Space S.X] [SecondCountableTopology S.X]

variable (a : (line S.A).Display) (b : (line T.A).Display) {y : S.X}

theorem pull_evaluate {k : ℕ} (v : (line T.A).RealForms ⊤ k)
    (ha : y ∈ a.base) (hb : projection C y ∈ b.base) :
    evaluate a.domain (a.e y) (read a ((line S.A).asBase (pull C v))) =
      Bidegree.back (Jacobian.hol (Display.along (projection C) a b) (a.e y))
        (evaluate b.domain (b.e (projection C y)) (read b ((line T.A).asBase v))) := by
  have he := (line T.A).pullReal_at (F := projection C) (line S.A) (project_hol C)
    v a b ha hb (show projection C y ∈ (⊤ : Opens T.X) from trivial)
  rw [real_read _ a le_top ha,real_read _ b le_top hb] at he
  exact he

variable (g : T.L.data.Metric)

theorem many_evaluate (ha : y ∈ a.base) (hb : projection C y ∈ b.base) (k : ℕ) :
    evaluate a.domain (a.e y) (read a (many (restricted C g) (unitForm S.A) k)) =
      Bidegree.back (Jacobian.hol (Display.along (projection C) a b) (a.e y))
        (evaluate b.domain (b.e (projection C y))
          (read b (many (cycle (A := T.A) ⟨T.L,g⟩) (unitForm T.A) k))) := by
  induction k with
  | zero =>
    change evaluate _ _ 1 = Bidegree.back _ (evaluate _ _ 1)
    rw [show evaluate a.domain (a.e y) 1 = 1 from map_one (ev ⟨_,a.to_domain ha⟩),
      show evaluate b.domain (b.e (projection C y)) 1 = 1 from map_one (ev ⟨_,b.to_domain hb⟩),
      map_one]
  | succ k ih =>
    let u := restricted C g
    let w := cycle (A := T.A) ⟨T.L,g⟩
    change evaluate a.domain (a.e y) (read a ((line S.A).asBase (pull C w.val)) *
      read a (many u (unitForm S.A) k)) =
      Bidegree.back (Jacobian.hol (Display.along (projection C) a b) (a.e y))
        (evaluate b.domain (b.e (projection C y)) (read b ((line T.A).asBase w.val) *
          read b (many w (unitForm T.A) k)))
    rw [wedge_eval,wedge_eval,map_mul,pull_evaluate C a b w.val ha hb,ih]

theorem pull_product (k : ℕ) :
    (line S.A).asBase (pull C (productCycle
      (List.ofFn (fun _ : Fin k => (⟨T.L,g⟩ : Factor T.A))) List.length_ofFn).val) =
    many (restricted C g) (unitForm S.A) k := by
  apply forms_ext
  intro a
  apply Bidegree.evaluate_ext
  intro z hz
  let y := a.e.symm z
  have ha : y ∈ a.base := a.from_domain hz
  obtain ⟨b,hb⟩ := (line T.A).displays_cover (projection C y)
  have he := many_evaluate C a b g ha hb k
  have hp := pull_evaluate C a b (productCycle
    (List.ofFn (fun _ : Fin k => (⟨T.L,g⟩ : Factor T.A))) List.length_ofFn).val ha hb
  rw [many_product] at he
  rw [show a.e y = z from a.e.right_inv hz.1] at he hp
  exact hp.trans he.symm

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.pull_product
