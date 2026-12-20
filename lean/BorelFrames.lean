module

public import FiberRotation

/-! # Measurable reference frames from a finite subcover

Number a finite subcover and take the first available local frame at
each point. For an open trivializing set, read this chosen frame in the
local frame and extend the resulting rotation by the identity outside.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000

namespace ANNS.FiberRotation
variable {Y ι : Type*} [TopologicalSpace Y]

structure FrameChoice (U : ι → Set Y) where
  count : ℕ
  chart : Fin count → ι
  opened : ∀ i, IsOpen (U i)
  covers : ∀ y, ∃ k, y ∈ U (chart k)

namespace FrameChoice

def ofCompact [CompactSpace Y] (U : ι → Set Y) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ y, ∃ i, y ∈ U i) : FrameChoice U := by
  choose s hs using isCompact_univ.elim_finite_subcover U ho
    (fun y _ => mem_iUnion.mpr (hc y))
  let e := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s,fun k => (e.symm k).val,ho,?_⟩
  intro y
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hm,hy⟩ := mem_iUnion.mp hi
  exact ⟨e ⟨i,hm⟩,by rw [e.symm_apply_apply]; exact hy⟩

variable {U : ι → Set Y} (F : FrameChoice U)

def candidates (y : Y) : Finset (Fin F.count) :=
  Finset.univ.filter (fun k => y ∈ U (F.chart k))

theorem available (y : Y) : (F.candidates y).Nonempty := by
  obtain ⟨k,hk⟩ := F.covers y
  exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩

def first (y : Y) : Fin F.count := (F.candidates y).min' (F.available y)

def index (y : Y) : ι := F.chart (F.first y)

theorem mem (y : Y) : y ∈ U (F.index y) :=
  (Finset.mem_filter.mp (Finset.min'_mem (F.candidates y) (F.available y))).2

theorem first_le {k : Fin F.count} {y : Y} (h : y ∈ U (F.chart k)) :
    F.first y ≤ k :=
  Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

def piece (k : Fin F.count) : Set Y := {y | F.first y = k}

theorem piece_eq (k : Fin F.count) :
    F.piece k = U (F.chart k) \ ⋃ j : {j : Fin F.count // j < k}, U (F.chart j) := by
  ext y
  constructor
  · intro h
    have he : F.first y = k := h
    refine ⟨he ▸ (show y ∈ U (F.chart (F.first y)) from F.mem y),?_⟩
    intro h'
    obtain ⟨j,hj⟩ := mem_iUnion.mp h'
    exact (not_lt.mpr (F.first_le hj)) (j.property.trans_eq he.symm)
  · intro h
    exact (F.first_le h.1).eq_of_not_lt (fun hlt =>
      h.2 (mem_iUnion.mpr ⟨⟨F.first y,hlt⟩,F.mem y⟩))

theorem disjoint : Pairwise (fun i j => Disjoint (F.piece i) (F.piece j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun y hi hj => hij ((show F.first y = i from hi).symm.trans hj)

theorem union_pieces : ⋃ k, F.piece k = univ :=
  eq_univ_of_forall (fun y => mem_iUnion.mpr ⟨F.first y,rfl⟩)

def factor (g : ι → ι → Y → ℂ) (i : ι) (y : Y) : ℂ :=
  if y ∈ U i then g i (F.index y) y else 1

def angle (g : ι → ι → Y → ℂ) (i : ι) (y : Y) : ℝ := (F.factor g i y).arg

theorem factor_eq (g : ι → ι → Y → ℂ) {i : ι} {y : Y} (h : y ∈ U i) :
    F.factor g i y = g i (F.index y) y := ite_eq_left h

section Frames
variable {V : Y → Type*} (e : ∀ i, ∀ y ∈ U i, V y)

/-- A reference frame selected independently of the chart where it is read. -/
def frame (y : Y) : V y := e (F.index y) y (F.mem y)

theorem frame_eq [∀ y, SMul ℂ (V y)] {g : ι → ι → Y → ℂ}
    (he : ∀ i j y (hi : y ∈ U i) (hj : y ∈ U j), e j y hj = g i j y • e i y hi)
    {i : ι} {y : Y} (hy : y ∈ U i) :
    F.frame e y = F.factor g i y • e i y hy := by
  rw [F.factor_eq g hy]
  exact he i (F.index y) y hy (F.mem y)

end Frames

theorem factor_unit {g : ι → ι → Y → ℂ}
    (hg : ∀ i j, ∀ y ∈ U i ∩ U j, ‖g i j y‖ = 1) (i : ι) (y : Y) :
    ‖F.factor g i y‖ = 1 := by
  by_cases h : y ∈ U i
  · rw [F.factor_eq g h]
    exact hg i _ y ⟨h,F.mem y⟩
  simp [factor,h]

variable [MeasurableSpace Y] [OpensMeasurableSpace Y]

theorem measurable_piece (k : Fin F.count) : MeasurableSet (F.piece k) := by
  rw [F.piece_eq]
  exact (F.opened _).measurableSet.diff (isOpen_iUnion fun j => F.opened _).measurableSet

theorem measurable_index [MeasurableSpace ι] : Measurable F.index := by
  intro s _
  have he : F.index ⁻¹' s = ⋃ k : {k : Fin F.count // F.chart k ∈ s}, F.piece k := by
    ext y
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨F.first y,h⟩,rfl⟩
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      change F.chart (F.first y) ∈ s
      rw [show F.first y = k.val from hk]
      exact k.property
  rw [he]
  exact MeasurableSet.iUnion (fun _ => F.measurable_piece _)

variable {g : ι → ι → Y → ℂ}

theorem measurable_factor (hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (i : ι) : Measurable (F.factor g i) := by
  apply measurable_of_isOpen
  intro s hs
  let W := fun k => (U i ∩ U (F.chart k)) ∩ g i (F.chart k) ⁻¹' s
  have ho (k) : IsOpen (W k) :=
    (hg i _).isOpen_inter_preimage ((F.opened i).inter (F.opened _)) hs
  have he : F.factor g i ⁻¹' s =
      ((U i)ᶜ ∩ (fun _ : Y => (1 : ℂ)) ⁻¹' s) ∪ ⋃ k, F.piece k ∩ W k := by
    ext y
    constructor
    · intro h
      change F.factor g i y ∈ s at h
      by_cases hy : y ∈ U i
      · rw [F.factor_eq g hy] at h
        exact Or.inr (mem_iUnion.mpr ⟨F.first y,rfl,⟨hy,F.mem y⟩,h⟩)
      · rw [factor,ite_eq_right hy] at h
        exact Or.inl ⟨hy,h⟩
    · intro h
      change F.factor g i y ∈ s
      rcases h with h | h
      · rw [factor,ite_eq_right h.1]
        exact h.2
      obtain ⟨k,hk,hw⟩ := mem_iUnion.mp h
      rw [F.factor_eq g hw.1.1,index,show F.first y = k from hk]
      exact hw.2
  rw [he]
  exact ((F.opened i).measurableSet.compl.inter (measurable_const hs.measurableSet)).union
    (MeasurableSet.iUnion (fun k => (F.measurable_piece k).inter (ho k).measurableSet))

theorem measurable_angle (hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (i : ι) : Measurable (F.angle g i) := (F.measurable_factor hg i).carg

theorem rotation_preserving (μ : Measure Y)
    (hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)) (i : ι) :
    MeasurePreserving (rotate (F.angle g i)) (μ.prod (volume.restrict period))
      (μ.prod (volume.restrict period)) :=
  measurePreserving μ (F.measurable_angle hg i)

end FrameChoice
end ANNS.FiberRotation

#print axioms ANNS.FiberRotation.FrameChoice.ofCompact
#print axioms ANNS.FiberRotation.FrameChoice.measurable_piece
#print axioms ANNS.FiberRotation.FrameChoice.measurable_index
#print axioms ANNS.FiberRotation.FrameChoice.frame_eq
#print axioms ANNS.FiberRotation.FrameChoice.rotation_preserving
