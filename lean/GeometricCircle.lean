import GeometricLaurent
import PrincipalPart
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Circle estimates for arbitrary coefficient classes

Recover the regular difference of principal parts from the punctured
overlap relation. Control mixed overlaps first and then all overlaps.
-/

open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion

namespace KT3.Leading
open KT3.PrincipalPart Metric ANNS.ChapterIII.FiberExpansion.Laurent
noncomputable section

variable {Y : TopCat.{0}} {I : Type} {U : I → Opens Y}
    {A : ComplexGeometry.Atlas Y} {a N : Edges U Torus}
    {ν : ℕ} {f : ℕ → I → Y → ℂ} {j k : I} {p : Y}

variable {R ρ M : ℝ} {V : I → Set Y}

/-- Supremum bound for the principal part alone. -/
def CircleBound (U : I → Opens Y) (ν : ℕ) (f : ℕ → I → Y → ℂ) (ρ M : ℝ) : Prop :=
  ∀ j p, p ∈ U j → ∀ w : ℂ, ‖w‖ = ρ →
    ‖KT3.PrincipalPart.part ν (fun l => f (l + 1) j p) w‖ ≤ M

theorem value_eq_part_add (ν : ℕ) (f : ℕ → I → Y → ℂ) (j : I) (p : Y) (w : ℂ) :
    value ν f j p w = KT3.PrincipalPart.part ν (fun l => f (l + 1) j p) w + f 0 j p := by
  rw [value, Finset.sum_range_succ', pow_zero, mul_one]
  rfl

/-- The transverse disc inside an overlap, only on mixed pairs. Its boundary
may be farther from the divisor in the k-coordinate than the test radius. -/
structure ChartDisc (a N : Edges U Torus) (ν : ℕ) (f : ℕ → I → Y → ℂ)
    (j k : I) (p : Y) (R ρ : ℝ) extends GeometricOverlap a N ν f j k p where
  onRight : ∀ w ∈ closedBall (0 : ℂ) R, base w ∈ U k
  coord : AnalyticOnNhd ℂ (fun w => w * L w) (closedBall 0 R)
  nonzero : ∀ w ∈ closedBall (0 : ℂ) R, w ≠ 0 → w * L w ≠ 0
  pull : ∀ l ≤ ν, AnalyticOnNhd ℂ (f l k ∘ base) (closedBall 0 R)
  radius : ∀ w ∈ Loop R, ρ ≤ ‖w * L w‖

def MixedDiscs (a N : Edges U Torus) (ν : ℕ) (f : ℕ → I → Y → ℂ)
    (V : I → Set Y) (R ρ : ℝ) : Prop :=
  ∀ j k p, p ∈ U j → p ∈ V k → Nonempty (ChartDisc a N ν f j k p R ρ)

namespace ChartDisc

variable (D : ChartDisc a N ν f j k p R ρ)

def raw (w : ℂ) : ℂ :=
  transition a j k p *
    KT3.PrincipalPart.part ν (fun l => f (l + 1) k (D.base w)) (w * D.L w) -
    KT3.PrincipalPart.part ν (fun l => f (l + 1) j p) w

def regular := Function.update D.raw 0 (f 0 j p - transition a j k p * f 0 k p)

theorem regular_off {w : ℂ} (hw : w ≠ 0) : D.regular w = D.raw w :=
  Function.update_of_ne hw _ _

/-- The overlap relation determines the missing value of the difference.
The constant term on the moving chart is evaluated along its moving base. -/
theorem raw_limit (hR : 0 < R) :
    Tendsto D.raw (𝓝[≠] 0) (𝓝 (f 0 j p - transition a j k p * f 0 k p)) := by
  have ht : Tendsto (f 0 k ∘ D.base) (𝓝[≠] 0) (𝓝 (f 0 k p)) := by
    have h := (D.pull 0 (Nat.zero_le _) 0 (mem_closedBall_self hR.le)).continuousAt.tendsto
    simp only [Function.comp_apply, D.base_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hg := D.glue.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h := hg.add ((tendsto_const_nhds (x := f 0 j p)).sub
    (ht.const_mul (transition a j k p)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with w
  rw [value_eq_part_add, value_eq_part_add, Function.comp_apply, raw]
  ring

theorem raw_analytic {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R) (hn : w ≠ 0) :
    AnalyticAt ℂ D.raw w := by
  have hk : AnalyticAt ℂ (fun z =>
      KT3.PrincipalPart.part ν (fun l => f (l + 1) k (D.base z)) (z * D.L z)) w := by
    refine Finset.analyticAt_fun_sum (Finset.range ν)
      (f := fun l z => f (l + 1) k (D.base z) * (z * D.L z)⁻¹ ^ (l + 1)) ?_
    intro l hl
    exact (D.pull _ (Finset.mem_range.mp hl) w hw).mul
      (((D.coord w hw).inv (D.nonzero w hw hn)).pow _)
  have hj : AnalyticAt ℂ (KT3.PrincipalPart.part ν (fun l => f (l + 1) j p)) w :=
    Finset.analyticAt_fun_sum (Finset.range ν)
      (f := fun l z => f (l + 1) j p * z⁻¹ ^ (l + 1))
      (fun l _ => analyticAt_const.mul ((analyticAt_id.inv hn).pow _))
  exact (analyticAt_const.mul hk).sub hj

/-- Removable singularity at the center follows from the punctured estimate. -/
theorem regular_analytic (hR : 0 < R) :
    AnalyticOnNhd ℂ D.regular (closedBall 0 R) := by
  have off (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) (hn : w ≠ 0) :
      AnalyticAt ℂ D.regular w :=
    (D.raw_analytic hw hn).congr ((eventually_ne_nhds hn).mono fun _ hz =>
      (D.regular_off hz).symm)
  intro w hw
  by_cases hn : w = 0
  · subst w
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      _ (continuousAt_update_same.mpr (D.raw_limit hR))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hR)] with z hz hz'
    exact (off z hz' hz).differentiableAt
  · exact off w hw hn

include D in
theorem estimate (hR : 0 < R) (hρ : 0 < ρ) (hb : CircleBound U ν f ρ M) :
    ‖transition a j k p * f 0 k p - f 0 j p‖ ≤ M := by
  have h := overlap_bound (m := ν) (a := fun l => f (l + 1) j p)
    (τ := transition a j k p) (w := fun z => z * D.L z) (M := M)
    hR hρ (D.regular_analytic hR) (point_norm _)
    (fun z l => f (l + 1) k (D.base z)) D.radius
    (fun z hz y hy => hb k _ (D.onRight _ (sphere_subset_closedBall hz)) y
      (mem_sphere_zero_iff_norm.mp hy))
    (fun z hz => D.regular_off (nz hR hz))
  rw [norm_sub_rev]
  simpa only [regular, Function.update_self] using h

end ChartDisc

/-- Passing through the same inner chart at the same point costs a factor of two. -/
theorem MixedDiscs.residual (hd : MixedDiscs a N ν f V R ρ) (ha : Cech.Closed a)
    (hR : 0 < R) (hρ : 0 < ρ) (hs : ∀ j, V j ⊆ (U j : Set Y))
    (hc : ∀ p, ∃ j, p ∈ V j) (hb : CircleBound U ν f ρ M) :
    Residual U (transition a) (f 0) (2 * M) := by
  intro i j x hi hj
  obtain ⟨k, hk⟩ := hc x
  obtain ⟨D⟩ := hd i k x hi hk
  obtain ⟨D'⟩ := hd j k x hj hk
  have he : transition a i j x * f 0 j x - f 0 i x =
      (transition a i k x * f 0 k x - f 0 i x) -
      transition a i j x * (transition a j k x * f 0 k x - f 0 j x) := by
    rw [mul_sub, ← mul_assoc, transition_mul ha i j k x hi hj (hs k hk)]
    ring
  rw [he, two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, show ‖transition a i j x‖ = 1 from point_norm _, one_mul]
  exact add_le_add (D.estimate hR hρ hb) (D'.estimate hR hρ hb)

end
end KT3.Leading

#print axioms KT3.Leading.value_eq_part_add
#print axioms KT3.Leading.ChartDisc.raw_limit
#print axioms KT3.Leading.ChartDisc.raw_analytic
#print axioms KT3.Leading.ChartDisc.regular_analytic
#print axioms KT3.Leading.ChartDisc.estimate
#print axioms KT3.Leading.MixedDiscs.residual