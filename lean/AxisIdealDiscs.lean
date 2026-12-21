import AxisIdealDiscsTube

/-! # Uniform closed overlap discs with the lower bound 1/2 -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open KT3.IdealSequence ANNS.ChapterIII.ComplexTangent Set
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)
    {j k : J} {p : Y}
    {V : J → Set Y} (E : P.Extension V) {R : ℝ}

/-- The whole closed normal disc in the first chart lies in the overlap.
The second coordinate stays over the prescribed base and has uniform
lower bound, also on the boundary circle. -/
def OverlapDiscs (V : J → Set Y) (r : ℝ) : Prop :=
  ∀ j k p, p ∈ O j → p ∈ V k → ∀ w : ℂ, ‖w‖ ≤ r →
    P.ray j p w ∈ P.W j ⊓ P.W k ∧ P.projectBase k (P.ray j p w) ∈ O k ∧
    (1 / 2 : ℝ) * ‖w‖ ≤ ‖P.w k (P.ray j p w)‖

theorem OverlapDiscs.mono {P : ProductCover i O n} {r s : ℝ}
    (h : P.OverlapDiscs V r) (hs : s ≤ r) : P.OverlapDiscs V s :=
  fun j k p hj hk w hw => h j k p hj hk w (hw.trans hs)

include E in
theorem overlap_discs [CompactSpace Y] [Finite J] (hR : 0 < R) (hprod : P.HasProducts R)
    (hu : P.UnitFrames) : ∃ r, 0 < r ∧ r < R ∧ P.OverlapDiscs V r := by
  obtain ⟨ε,hε,he⟩ := (Metric.nhds_basis_closedBall (x := (0 : ℂ))).mem_iff.mp (E.mixed_tube hu)
  have hr := lt_of_le_of_lt (min_le_right ε (R / 2)) (half_lt_self hR)
  refine ⟨min ε (R / 2),lt_min hε (half_pos hR),hr,?_⟩
  intro j k p hj hk w hw
  have hw' : w ∈ Metric.closedBall (0 : ℂ) ε := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hw.trans (min_le_left _ _)
  obtain ⟨⟨he',hk'⟩,hL⟩ := he hw' j k p (subset_closure ⟨hj,hk⟩)
  obtain ⟨hj',_,hwj⟩ := P.product_ray hprod hj (hw.trans_lt hr)
  refine ⟨⟨hj',hk'⟩,(P.project hk').1,?_⟩
  have h₁ : P.w k (P.ray j p w) =
      E.ratio j k (P.ray j p w) * Atlas.extend (eqn (E.frame j)) (P.ray j p w) :=
    (op_eq (E.frame j) (P.frame k) he' hk').self_of_nhds
  have h₂ : Atlas.extend (eqn (E.frame j)) (P.ray j p w) = w :=
    (E.agrees j _ he' hj').trans hwj
  rw [h₁,h₂,norm_mul]
  exact mul_le_mul_of_nonneg_right hL.le (norm_nonneg _)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.OverlapDiscs.mono
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.overlap_discs
