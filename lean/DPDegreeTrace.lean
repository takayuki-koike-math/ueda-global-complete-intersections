import ANNS.ChapterIII.ChernIntersectionProduct
import ANNS.ChapterIII.CurvePullClass

/-! # §5. Replacing a pulled-back closed two-form by the curvature in its class -/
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

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (u : (line A).ClosedReal ⊤ 2) (v : Factor A)

def times (η : ScalarForm A) := wedge ((line A).asBase u.val) η

theorem times_closed {η : ScalarForm A} (he : ClosedTest η) : ClosedTest (times u η) := by
  intro a
  have h : d (direction a.domain) (read a ((line A).asBase u.val)) = 0 := Pairing.closed_real u a
  have ht : read a ((line A).asBase u.val) ∈ totalDegree a.domain 2 :=
    (u.val.property.2 ⟨a,le_top⟩).1
  have hh : d (direction a.domain) (read a η) = 0 := he a
  change d (direction a.domain) (read a ((line A).asBase u.val) * read a η) = 0
  rw [wedge_closed_right ht hh,h,zero_mul]

theorem commute_local {n : ℕ} {Ω : Opens (H n)} {w z : Local Ω}
    (hw : w ∈ totalDegree Ω 2) (hz : z ∈ degree Ω 1 1) : w * z = z * w := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,_,hu⟩ := h
    have he := wedge_comm hu hz
    rw [pow_mul] at he
    simpa using he
  | zero => rw [zero_mul,mul_zero]
  | add _ _ _ _ h e => rw [add_mul,mul_add,h,e]
  | smul _ _ _ h => rw [smul_mul_assoc,mul_smul_comm,h]

theorem times_comm (η : ScalarForm A) :
    times u (times (cycle v) η) = times (cycle v) (times u η) := by
  apply forms_ext
  intro a
  change read a ((line A).asBase u.val) * (read a (curvature v.metric) * read a η) =
    read a (curvature v.metric) * (read a ((line A).asBase u.val) * read a η)
  have ht : read a ((line A).asBase u.val) ∈ totalDegree a.domain 2 :=
    (u.val.property.2 ⟨a,le_top⟩).1
  rw [← mul_assoc,commute_local ht
    (curvature_type v.metric a),mul_assoc]

def many (η : ScalarForm A) : ℕ → ScalarForm A
  | 0 => η
  | k+1 => times u (many η k)

theorem many_closed {η : ScalarForm A} (he : ClosedTest η) (k : ℕ) : ClosedTest (many u η k) := by
  induction k with
  | zero => exact he
  | succ _ ih => exact times_closed u ih

theorem many_comm (η : ScalarForm A) (k : ℕ) :
    times (cycle v) (many u η k) = many u (times (cycle v) η) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [many,many,← times_comm,ih]

theorem many_trace (t : Trace A) (h : (line A).drClass ⊤ 2 u = cl v)
    {η : ScalarForm A} (he : ClosedTest η) (k : ℕ) :
    t.eval (many u η k) = t.eval (many (cycle v) η k) := by
  induction k generalizing η with
  | zero => rfl
  | succ k ih =>
    refine (t.evalTwo_congr _ (many_closed u he k) u (cycle v) h).trans ?_
    change t.eval (times (cycle v) (many u η k)) =
      t.eval (times (cycle v) (many (cycle v) η k))
    rw [many_comm,many_comm]
    exact ih (times_closed _ he)

theorem many_product (k : ℕ) :
    many (cycle v) (unitForm A) k = product (List.ofFn fun _ : Fin k => v) := by
  induction k with
  | zero => rw [List.ofFn_zero];rfl
  | succ k ih => rw [List.ofFn_succ,many,ih];rfl

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.many_trace
#print axioms KT3.CI.DP.Degree.many_product
