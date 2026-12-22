import SemiBergman
import ANNS.ChapterIII.OhsawaSemipositiveMetric

/-! # Semipositivity of the regularized Bergman weight, including its base locus

The profile here keeps the second argument constant in the regularized maximum.
It is constant near a common zero, and convex nondecreasing in the logarithm
of the sum of squares wherever that sum is positive.
-/

open TopologicalSpace Filter Set
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict
open ComplexGeometry.AnalyticGeometry.Exhaustion
open Ohsawa (kernel levi levi_near levi_const)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000

namespace KT3.CI.Semi
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {n r : ℕ} {f : Fin r → X → ℂ}

private def profile (a t : ℝ) := kernel.regularized (t,threshold a)

private theorem profile_levi {g : H n → ℝ} {y : H n} (a : ℝ)
    (d : ContDiffAt ℝ 2 g y) (h : (matrix g y).PosSemidef) :
    (matrix (profile a ∘ g) y).PosSemidef := by
  have hs : ContDiff ℝ ∞ (profile a) :=
    kernel.contDiff_regularized.comp (contDiff_id.prodMk contDiff_const)
  have hm : Monotone (profile a) :=
    fun _ _ e => kernel.monotone_regularized ⟨e,le_rfl⟩
  have hc : ConvexOn ℝ univ (profile a) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ u v hu hv huv
    have t := kernel.convexOn_regularized.2 (x := (x,threshold a))
      (y := (y,threshold a)) trivial trivial hu hv huv
    have e : u • (x,threshold a) + v • (y,threshold a) =
        (u • x + v • y,threshold a) := by
      ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add]
      rw [← add_smul,huv,one_smul]
    rwa [e] at t
  have e := hs.differentiable (by simp)
  have c := hc.monotoneOn_deriv fun z _ => e z
  rw [Chain.scalar_matrix d (hs.contDiffAt.of_le (by simp))]
  exact (h.smul (Chain.monotone_deriv isOpen_univ (hm.monotoneOn _) (mem_univ _))).add
    ((Chain.rankOne_nonneg _ _).smul (Chain.monotone_deriv isOpen_univ c (mem_univ _)))

theorem cutoff_smooth (a : ℝ) (h : ∀ i, A.Good (f i) x) :
    A.RealCAt ∞ (fun z => upperLog kernel a (∑ i, ‖f i z‖ ^ 2)) x :=
  (upper_smooth kernel a).contDiffAt.comp _ (show ContDiffAt ℝ ∞
    ((fun z => ∑ i, ‖f i z‖ ^ 2) ∘ (A.chart x).e.symm) ((A.chart x).e x) from bergman_smooth h)

theorem cutoff_levi (b : A.Pure n) (a : ℝ) (h : ∀ i, A.Good (f i) x) :
    (levi b (fun z => upperLog kernel a (∑ i, ‖f i z‖ ^ 2)) x).PosSemidef := by
  let s (z : X) := ∑ i, ‖f i z‖ ^ 2
  have hs : A.RealCAt ∞ s x := bergman_smooth h
  change (levi b (upperLog kernel a ∘ s) x).PosSemidef
  by_cases hp : 0 < s x
  · have hd : ContDiffAt ℝ ∞ (s ∘ (b.coord x).symm) (b.coord x x) :=
      (Atlas.realC_iff (b.admitted x) (b.mem x)).mp hs
    have nz : (s ∘ (b.coord x).symm) (b.coord x x) ≠ 0 := by
      rw [Function.comp_apply,(b.coord x).left_inv (b.mem x)]
      exact hp.ne'
    have e : (upperLog kernel a ∘ s) =ᶠ[𝓝 x] profile a ∘ Real.log ∘ s := by
      filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hp)] with z hz
      exact ite_eq_left hz
    rw [levi_near b e]
    exact profile_levi a ((hd.log nz).of_le (by simp)) (bergman_levi b h hp)
  have e : (upperLog kernel a ∘ s) =ᶠ[𝓝 x] (fun _ => threshold a) := by
    have t := (not_lt.mp hp).trans_lt (Real.exp_pos (threshold a - 3))
    filter_upwards [hs.continuousAt.eventually (gt_mem_nhds t)] with z hz
    exact upper_small kernel a hz
  rw [levi_near b e,levi_const]
  exact Matrix.PosSemidef.zero

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.cutoff_smooth
#print axioms KT3.CI.Semi.cutoff_levi
