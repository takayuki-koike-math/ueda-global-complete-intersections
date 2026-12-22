import ANNS.ChapterIII.UedaComponents

/-! # Recurrence of a unitary character in real turn coordinates -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.CI.CLPT
noncomputable section
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ANNS.ChapterIII.ComplexGeometry.Atlas X) (e : Cech.Class X ℝ ≃ₗ[ℝ] E)

theorem gaps {B : Type} [MetricSpace B] [CompactSpace B] (f : ℕ → B) (k : ℕ)
    {δ : ℝ} (h : 0 < δ) : ∃ i j, i + k < j ∧ dist (f i) (f j) < δ := by
  obtain ⟨z,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := f) (fun _ => Set.mem_univ _)
  obtain ⟨i,hi⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ h
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop i).and
    (hφ.tendsto_atTop.eventually (eventually_gt_atTop (φ i + k)))).exists
  exact ⟨φ i,φ j,hj',hi i le_rfl j hj⟩

include A in
/-- For any prescribed lower threshold on the exponent there is a larger
multiple lying in the real image with an arbitrarily small real lift. -/
theorem small_turn (u : Cech.Class X Torus) (k : ℕ)
    {S : Set E} (hS : S ∈ 𝓝 0) :
    ∃ m : ℕ, k < m ∧ ∃ x : Cech.Class X ℝ, e x ∈ S ∧ onClass X turn x = m • u := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨D,hD⟩ := exists_larger A e.toLinearMap
  let := unitaryMetric A e hD
  let := compact_unitary A e hD
  obtain ⟨i,j,hj',h⟩ := gaps (fun n : ℕ => n • u) k (lt_min hD.pos hε)
  change quotientLength e.toLinearMap D (j • u - i • u) < min D ε at h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have hm : j • u - i • u ∈ Set.range (onClass X turn) := by
    by_contra hn
    rw [quotient_outside _ _ hn] at h₁
    exact lt_irrefl _ h₁
  rw [quotientLength,ite_eq_left hm] at h₂
  have ha : (lengths e.toLinearMap (j • u - i • u)).Nonempty := by
    obtain ⟨x,hx⟩ := hm
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hb⟩ := exists_lt_of_csInf_lt ha h₂
  refine ⟨j - i,by omega,x,hs (Metric.mem_ball.mpr ?_),?_⟩
  · rw [dist_zero_right]
    exact hb
  · rw [hx,sub_eq_iff_eq_add,← add_nsmul,Nat.sub_add_cancel (by omega)]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.gaps
#print axioms KT3.CI.CLPT.small_turn
