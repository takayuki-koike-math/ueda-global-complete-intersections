module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.Prod

/-! # Measurable rotations in a family of angular coordinates

Use the half-open interval as a system of representatives of the circle.
The angular shift can depend measurably on the base point. No finiteness
assumption on the measure of the base is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000

namespace ANNS.FiberRotation

abbrev period : Set ℝ := Ico 0 (2 * Real.pi)

def shift (a t : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 (t + a)

local notation "T" => (2 * Real.pi)
local instance : Fact (0 < T) := ⟨Real.two_pi_pos⟩

def repr (z : AddCircle T) : ℝ := (AddCircle.equivIco T 0 z).val

theorem repr_coe (t : ℝ) : repr (t : AddCircle T) = toIcoMod Real.two_pi_pos 0 t := by
  rw [repr, AddCircle.coe_equivIco_mk_apply, toIcoMod_eq_fract_mul]

theorem coe_repr (z : AddCircle T) : (repr z : AddCircle T) = z :=
  AddCircle.coe_equivIco

theorem repr_mem {t : ℝ} (ht : t ∈ period) : repr (t : AddCircle T) = t := by
  rw [repr_coe,toIcoMod_eq_self,zero_add]
  exact ht

theorem shift_eq (a t : ℝ) : shift a t = repr ((t : AddCircle T) + (a : AddCircle T)) := by
  rw [← AddCircle.coe_add,repr_coe]
  rfl

theorem shift_mem (a t : ℝ) : shift a t ∈ period := by
  simpa only [zero_add,shift,period] using toIcoMod_mem_Ico Real.two_pi_pos 0 (t + a)

theorem shift_inverse (a : ℝ) {t : ℝ} (ht : t ∈ period) : shift (-a) (shift a t) = t := by
  rw [shift_eq,shift_eq,coe_repr,AddCircle.coe_neg,add_neg_cancel_right,repr_mem ht]

theorem measurable_repr : Measurable repr := by
  apply measurable_of_continuousOn_compl_singleton ((0 : ℝ) : AddCircle T)
  intro z hz
  exact (continuous_subtypeVal.continuousAt.comp
    (AddCircle.continuousAt_equivIco T 0 hz)).continuousWithinAt

theorem project_preserving :
    MeasurePreserving (fun t : ℝ => (t : AddCircle T)) (volume.restrict period) volume := by
  rw [period,Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using AddCircle.measurePreserving_mk T 0

theorem repr_preserving : MeasurePreserving repr volume (volume.restrict period) := by
  refine ⟨measurable_repr,?_⟩
  have h : (repr ∘ (fun t : ℝ => (t : AddCircle T))) =ᵐ[volume.restrict period] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact repr_mem ht
  rw [← project_preserving.map_eq,Measure.map_map measurable_repr project_preserving.measurable,
    Measure.map_congr h,Measure.map_id]

theorem shift_preserving (a : ℝ) :
    MeasurePreserving (shift a) (volume.restrict period) (volume.restrict period) := by
  have h := repr_preserving.comp
    ((measurePreserving_add_right volume (a : AddCircle T)).comp project_preserving)
  rw [show shift a = _ from funext (shift_eq a)]
  exact h

variable {Y : Type*}

def rotate (angle : Y → ℝ) (p : Y × ℝ) : Y × ℝ := (p.1, shift (angle p.1) p.2)

theorem mem (angle : Y → ℝ) (p : Y × ℝ) : (rotate angle p).2 ∈ period := shift_mem _ _

theorem inverse (angle : Y → ℝ) {p : Y × ℝ} (hp : p.2 ∈ period) :
    rotate (-angle) (rotate angle p) = p :=
  Prod.ext rfl (shift_inverse (angle p.1) hp)

theorem bijOn (angle : Y → ℝ) :
    BijOn (rotate angle) (univ ×ˢ period) (univ ×ˢ period) := by
  refine ⟨fun p _ => ⟨trivial,mem angle p⟩,?_,?_⟩
  · intro p hp q hq h
    exact (inverse angle hp.2).symm.trans ((congrArg (rotate (-angle)) h).trans (inverse angle hq.2))
  · intro p hp
    exact ⟨rotate (-angle) p,⟨trivial,mem _ _⟩,by simpa only [neg_neg] using inverse (-angle) hp.2⟩

variable [MeasurableSpace Y] {angle : Y → ℝ}

theorem measurable_rotate (ha : Measurable angle) : Measurable (rotate angle) := by
  have h : Measurable (fun p : Y × ℝ => shift (angle p.1) p.2) := by
    simp only [shift_eq]
    exact measurable_repr.comp ((project_preserving.measurable.comp measurable_snd).add
      (project_preserving.measurable.comp (ha.comp measurable_fst)))
  exact measurable_fst.prodMk h

theorem measurePreserving (μ : Measure Y) (ha : Measurable angle) :
    MeasurePreserving (rotate angle) (μ.prod (volume.restrict period))
      (μ.prod (volume.restrict period)) := by
  have hm := measurable_rotate ha
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro y
  have h : MeasurableSet (Prod.mk y ⁻¹' s) :=
    (measurable_const.prodMk measurable_id) hs
  exact (shift_preserving (angle y)).measure_preimage h.nullMeasurableSet

end ANNS.FiberRotation

#print axioms ANNS.FiberRotation.inverse
#print axioms ANNS.FiberRotation.bijOn
#print axioms ANNS.FiberRotation.measurePreserving

