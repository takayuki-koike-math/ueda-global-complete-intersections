import NormalCircle
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import StokesLimit

/-!
# The oriented residue integral

The base X may be a finite disjoint union of compact chart pieces, with the
partition weights included in the coefficients. Evaluate on the positive
angular vector first. The minus sign comes from moving the test one-form
past dw. Each term with an angular argument of the smooth numerator has a
factor r, and the corresponding horizontal derivative of w vanishes at r=0.
-/
set_option maxHeartbeats 385000
namespace KT3.Normal
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {d : ℕ}

/-- The holomorphic part of the integrand factors through an alternating
tensor of degree d+1 on the d-dimensional holomorphic tangent space.
The remaining antiholomorphic slots and the partition weights are fixed. -/
structure Excess (d : ℕ) where
  count : ℕ
  form : Fin count → (Fin d → ℂ) [⋀^Fin (d+1)]→ₗ[ℂ] ℂ
  args : Fin count → Fin (d+1) → (Fin d → ℂ)

def Excess.value (a : Excess d) := ∑ i, a.form i (a.args i)

theorem Excess.vanish (a : Excess d) : a.value = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply AlternatingMap.map_linearDependent
  intro h
  have hle := h.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
  omega

structure Patch (X : Type) [TopologicalSpace X] (d : ℕ) extends Disc X where
  theta : X → ℂ
  hol : X → Excess d
  tangential : ℝ × X × ℝ → ℂ
  horizontal : ℝ × X × ℝ → Fin (2*d) → ℂ
  mixed : ℝ × X × ℝ → Fin (2*d) → ℂ
  ct : Continuous tangential
  ch : ∀ i, Continuous (fun p => horizontal p i)
  cm : ∀ i, Continuous (fun p => mixed p i)
  restriction : ∀ x t, tangential (0,x,t) = theta x - (hol x).value
  base : ∀ x t i, horizontal (0,x,t) i = 0

namespace Patch
variable (P : Patch X d)

def err (p : ℝ × X × ℝ) :=
  ∑ i : Fin (2*d), P.horizontal p i * P.mixed p i

def angular (r : ℝ) (x : X) (t : ℝ) := P.D x (r • dir t) (Complex.I * dir t)

def raw (r : ℝ) (x : X) (t : ℝ) :=
  (-(deriv (fun s => P.w x (r • dir s)) t) * P.tangential (r,x,t) +
    r • P.err (r,x,t)) / P.w x (r • dir t)

def scaled (r : ℝ) (x : X) (t : ℝ) :=
  (-P.angular r x t * P.tangential (r,x,t) + P.err (r,x,t)) /
    P.mean x (r • dir t) (dir t)

theorem raw_eq {r : ℝ} (hr : r ≠ 0) (x : X) (t : ℝ) :
    P.raw r x t = P.scaled r x t := by
  unfold raw scaled angular
  rw [(P.along x r t).deriv,P.radial,Complex.real_smul,Complex.real_smul,Complex.real_smul]
  rw [← mul_neg, mul_assoc, ← mul_add]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr)

theorem scaled_zero (x : X) (t : ℝ) :
    P.scaled 0 x t = -Complex.I * P.theta x := by
  have hn := mul_ne_zero (P.transverse x) (dir_ne t)
  simp only [scaled,angular,err,zero_smul,P.linear,P.restriction,Excess.vanish,
    sub_zero,P.base,zero_mul,Finset.sum_const_zero,add_zero,P.mean_zero]
  apply (div_eq_iff hn).mpr
  ring

def clamp (r : ℝ) := min P.R (max 0 r)

theorem clamp_eq {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ P.R) : P.clamp r = r := by
  rw [clamp,max_eq_right hr,min_eq_right hR]

variable [LocallyCompactSpace X] [FirstCountableTopology X]

theorem continuous_scaled :
    Continuous (fun p : (ℝ × X) × ℝ => P.scaled (P.clamp p.1.1) p.1.2 p.2) := by
  have cr : Continuous (fun p : (ℝ × X) × ℝ => P.clamp p.1.1) :=
    continuous_const.min (continuous_const.max continuous_fst.fst)
  have cx : Continuous (fun p : (ℝ × X) × ℝ => p.1.2) := continuous_fst.snd
  have ct : Continuous (fun p : (ℝ × X) × ℝ => dir p.2) := continuous_dir.comp continuous_snd
  have cp := cr.prodMk (cx.prodMk continuous_snd)
  have ca := (P.cont.comp (cx.prodMk (cr.smul ct))).clm_apply ((continuous_const (y := Complex.I)).mul ct)
  have ce : Continuous (fun p => P.err p) :=
    continuous_finsetSum _ fun i _ => (P.ch i).mul (P.cm i)
  refine ((ca.neg.mul (P.ct.comp cp)).add (ce.comp cp)).div
    (P.continuous_mean.comp (cx.prodMk ((cr.smul ct).prodMk ct))) ?_
  intro p
  exact P.mean_ne _ (le_min P.pos.le (le_max_left _ _)) (min_le_left _ _) _

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

def radialIntegral (r : ℝ) :=
  ∫ x, ∫ t in Icc (0:ℝ) (2*Real.pi), P.raw r x t ∂volume ∂μ

def regularIntegral (r : ℝ) :=
  ∫ x, ∫ t in Icc (0:ℝ) (2*Real.pi), P.scaled (P.clamp r) x t ∂volume ∂μ

theorem continuous_regular : Continuous (P.regularIntegral μ) := by
  have h : Continuous fun p : ℝ × X =>
      ∫ t in Icc (0:ℝ) (2*Real.pi), P.scaled (P.clamp p.1) p.2 t :=
    continuous_parametric_integral_of_continuous (X := ℝ × X) (Y := ℝ)
      (μ := volume) (E := ℂ) (s := Icc (0:ℝ) (2 * Real.pi))
      (f := fun (p : ℝ × X) (t : ℝ) => P.scaled (P.clamp p.1) p.2 t)
      (by exact P.continuous_scaled) isCompact_Icc
  have g := continuous_parametric_integral_of_continuous (μ := μ)
    (X := ℝ) (Y := X) (E := ℂ) (s := univ)
    (f := fun (r : ℝ) (x : X) => ∫ t in Icc (0:ℝ) (2*Real.pi), P.scaled (P.clamp r) x t)
    h isCompact_univ
  simp only [Measure.restrict_univ] at g
  exact g

omit [LocallyCompactSpace X] [FirstCountableTopology X] [OpensMeasurableSpace X]
  [CompactSpace X] [IsFiniteMeasure μ] in
theorem regular_zero :
    P.regularIntegral μ 0 = -(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, P.theta x ∂μ := by
  rw [regularIntegral, P.clamp_eq le_rfl P.pos.le, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [scaled_zero,setIntegral_const,measureReal_def,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

/-- The signed residue is derived from the polar expression before
cancelling the angular r, for arbitrary (not pre-normalized) theta. -/
theorem residue_limit :
    Tendsto (P.radialIntegral μ) (𝓝[>] (0:ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, P.theta x ∂μ)) := by
  rw [← P.regular_zero μ]
  apply ((P.continuous_regular μ).continuousWithinAt (x := 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)]
    with r hr hR
  have h : 0 < r := hr
  have h' : r < P.R := hR
  simp only [regularIntegral,radialIntegral,P.clamp_eq h.le h'.le,P.raw_eq h.ne']

end Patch
end
end KT3.Normal
#print axioms KT3.Normal.Excess.vanish
#print axioms KT3.Normal.Patch.raw_eq
#print axioms KT3.Normal.Patch.scaled_zero
#print axioms KT3.Normal.Patch.continuous_scaled
#print axioms KT3.Normal.Patch.continuous_regular
#print axioms KT3.Normal.Patch.regular_zero
#print axioms KT3.Normal.Patch.residue_limit
