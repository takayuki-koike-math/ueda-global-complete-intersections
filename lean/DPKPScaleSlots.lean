import DPDegreeTop
import ANNS.ChapterIII.SerreCompactFiniteness
import ANNS.ChapterIII.ChernProductSlots

/-! # Scaling the first Chern product for the auxiliary cuts -/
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
namespace KT3.CI.DP.Hilbert
noncomputable section
open Bidegree Bidegree.WithFrame
open HolBundle.Presentation
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open Bidegree.WithFrame.Connection CurrentDR CurrentDR.Pairing ChernProduct
open MeasureTheory CurveIndex

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] {n k : ℕ}

theorem power_slot (t : Trace T.A) (l r : List (Factor T.A))
    (v w : Factor T.A) (he : Line.cl w.obj = k • Line.cl v.obj) :
    t.number (l ++ w :: r) = (k : ℂ) * t.number (l ++ v :: r) := by
  have := Serre.compact_countable T.A
  have ha := example_2_31_i T.A.manifold
  induction k generalizing w with
  | zero =>
    rw [zero_smul] at he
    have h := t.slot_add l r (cl_add ha w w w (by rw [he,add_zero]))
    rw [Nat.cast_zero,zero_mul]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | succ k ih =>
    let L := Line.power v.obj k
    let u : Factor T.A := ⟨L,L.data.metric_exists.some⟩
    have eu : Line.cl u.obj = k • Line.cl v.obj := Line.power_class _ _
    have hw : Line.cl w.obj = Line.cl u.obj + Line.cl v.obj := by
      rw [he,eu,succ_nsmul]
    rw [t.slot_add l r (cl_add ha u v w hw),ih u eu,Nat.cast_succ,add_mul,one_mul]

theorem power_product (t : Trace T.A) (l : List (Factor T.A))
    (v w : Factor T.A) (he : Line.cl w.obj = k • Line.cl v.obj) (n : ℕ) :
    t.number (l ++ List.ofFn (fun _ : Fin n => w)) =
      (k : ℂ)^n * t.number (l ++ List.ofFn (fun _ : Fin n => v)) := by
  induction n generalizing l with
  | zero => rw [pow_zero,one_mul,List.ofFn_zero,List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,power_slot t l _ v w he]
    have hr := ih (l ++ [v])
    rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append] at hr
    rw [hr,pow_succ',mul_assoc]

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.power_slot
#print axioms KT3.CI.DP.Hilbert.power_product
