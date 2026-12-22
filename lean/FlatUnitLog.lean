import HodgeGauge
import ANNS.ChapterIII.LogNormBranch

/-! # Lemma 2.2. A smooth real logarithm of a local unit multiplier

Use the ANNS branch centred at the given value, including when that
value is on the principal branch cut. The real parameter is measured
in turns with the sign of the connection formula.
-/

open TopologicalSpace Filter
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Pluriharmonic.Punctured
open scoped Topology ContDiff

namespace KT3.CI.Deformation
noncomputable section

private theorem imaginary_turn (w : ℂ) (h : w.re = 0) :
    HodgeGauge.factor * ((w.im / (-(2 * Real.pi)) : ℝ) : ℂ) = w := by
  refine Eq.trans ?_ (Complex.re_add_im w)
  rw [h,Complex.ofReal_zero,zero_add,HodgeGauge.factor,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem unit_log {X : TopCat.{0}} {A : Atlas X} {q : ℕ}
    (b : A.Pure (q+1)) (U : Opens X) (u : X → ℂ) (h : ∀ x ∈ U, ‖u x‖ = 1)
    (hu : ∀ t x, x ∈ U → x ∈ (b.coord t).source →
      ContDiffAt ℝ ∞ (fun z => u ((b.coord t).symm z)) (b.coord t x))
    (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ∃ p : X → ℝ,
      (∀ y ∈ V, Complex.exp (HodgeGauge.factor * (p y : ℂ)) = u y) ∧
      (∀ t y, y ∈ V → y ∈ (b.coord t).source →
        ContDiffAt ℝ ∞ (fun z => p ((b.coord t).symm z)) (b.coord t y)) := by
  have hn (y : X) (hy : y ∈ U) : u y ∈ domain :=
    norm_ne_zero_iff.mp ((h y hy).trans_ne one_ne_zero)
  obtain ⟨D,hd,ho,ha,hr⟩ := branch_near (hn x hx)
  have hc : ContinuousAt u x := by
    refine ((hu x x hx (b.mem x)).continuousAt.comp
      ((b.coord x).continuousAt (b.mem x))).congr ?_
    filter_upwards [(b.coord x).eventually_left_inverse (b.mem x)] with y hy
    exact congrArg u hy
  obtain ⟨V,hv,hop,hx'⟩ := mem_nhds_iff.mp
    (inter_mem (U.isOpen.mem_nhds hx) (hc (ho.mem_nhds hd)))
  refine ⟨⟨V,hop⟩,hx',fun _ hy => (hv hy).1,
    fun y => (branch (u x) (u y)).im / (-(2 * Real.pi)),?_,?_⟩
  · intro y hy
    have hz := hr (u y) (hv hy).2
    rw [h y (hv hy).1,Real.log_one] at hz
    rw [imaginary_turn _ hz.symm,branch_exp (hn x hx) (hn y (hv hy).1)]
  · intro t y hy ht
    have hz : u ((b.coord t).symm (b.coord t y)) ∈ D := by
      rw [(b.coord t).left_inv ht]
      exact (hv hy).2
    have hs := ((ha _ hz).contDiffAt (n := ∞)).restrict_scalars ℝ
    have hb := hs.comp (f := fun z => u ((b.coord t).symm z)) (b.coord t y)
      (hu t y (hv hy).1 ht)
    exact (Complex.imCLM.contDiff.contDiffAt.comp (b.coord t y) hb).div_const _

end
end KT3.CI.Deformation

#print axioms KT3.CI.Deformation.unit_log
