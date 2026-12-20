import ANNS.ChapterIII.UedaEuclidean
import ANNS.ChapterIII.UedaQuotientMetric
import ANNS.ChapterIII.FiberUnitaryPowers

/-!
# A nonzero leading section forces the flat class in (4.13)

The zero right hand side of the scalar Ueda estimate suffices. There is
no regularity assumption on the intersections of the cover.
-/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.Leading
noncomputable section
variable {Y : TopCat.{0}} {I : Type} {U : I → Opens Y}
  {a N : Edges U Torus}

theorem transition_add (a b : Edges U Torus) (j k : I) (p : Y) :
    transition (a + b) j k p = transition a j k p * transition b j k p := by
  unfold transition
  rw [← point_add]
  congr 1
  unfold Transition.value
  split
  · rfl
  · rw [add_zero]

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (A : ComplexGeometry.Atlas Y)
  (hu : iSup U = ⊤) (ha : Cech.Closed a) (hN : Cech.Closed N)

theorem class_zero_of_section {f : I → Y → ℂ} (hf : Hol A U f)
    (h : ∀ j k p, p ∈ U j → p ∈ U k → transition a j k p * f k p = f j p)
    (nonzero : ∃ j p, p ∈ U j ∧ f j p ≠ 0) :
    Cech.classOf hu a ha = 0 := by
  obtain ⟨n,e,D,hD⟩ := distance_data A
  obtain ⟨K,hK,est⟩ := euclidean A hu hD
  have hr : Residual U (transition a) f 0 := by
    intro j k p hj hk
    rw [h j k p hj hk, sub_self, norm_zero]
  obtain ⟨hb,h0⟩ := (residual_iff le_rfl).mp hr
  obtain ⟨hf',hest⟩ := est a ha f hf hb
  obtain ⟨j,p,hp,hp'⟩ := nonzero
  have pos : 0 < supNorm U f := (norm_pos_iff.mpr hp').trans_le (norm_le_sup hf' hp)
  apply (quotient_zero_iff A e hD _).mp
  apply le_antisymm _ (quotient_nonneg hD _)
  apply le_of_mul_le_mul_right _ pos
  rw [zero_mul]
  exact hest.trans ((mul_le_mul_of_nonneg_left h0 hK.le).trans_eq (mul_zero _))

theorem leading_class {m : ℕ} {f : I → Y → ℂ} (hf : Hol A U f)
    (h : ∀ j k p, p ∈ U j → p ∈ U k →
      transition a j k p * transition N j k p ^ m * f k p = f j p)
    (nonzero : ∃ j p, p ∈ U j ∧ f j p ≠ 0) :
    Cech.classOf hu a ha = -(m • Cech.classOf hu N hN) := by
  have hc : Cech.Closed (a + (m : ℤ) • N) := by
    unfold Cech.Closed
    rw [map_add,ha,closed_power hN,add_zero]
  have hz := class_zero_of_section A hu hc hf (by
    intro j k p hj hk
    rw [transition_add,transition_power,zpow_natCast]
    exact h j k p hj hk) nonzero
  rw [add_class hu _ _ ha (closed_power hN _),class_power hu hN,natCast_zsmul] at hz
  exact eq_neg_of_add_eq_zero_left hz

end
end KT3.Leading
#print axioms KT3.Leading.transition_add
#print axioms KT3.Leading.class_zero_of_section
#print axioms KT3.Leading.leading_class
