import LinearInverse

/-! # Common factors for normalized inverse series, including resonant jets -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open JetEquations ANNS.ChapterIII.PowerSeries



open Radial
variable {F : Coefficients U (Fin (r+1))} {M : ℝ} {w : H (r+1)}

/-- A radial homogeneous vector term is the product of the variable
with the polynomial obtained by shifting the first component. -/
theorem k2_term {d : ℕ}
    (hr : ∀ v : H (r+1), ∃ c : ℂ, Term (blocks F j p d) v = c • v) (w : H (r+1)) :
    Term (blocks F j p d) w = factorTerm F j p d w • w := by
  let Q := blocks F j p d
  have first (v : H (r+1)) : Term Q v 0 = factorTerm F j p d v * v 0 := by
    obtain ⟨c,hc⟩ := hr (wipe 0 v)
    have hz : Term Q (wipe 0 v) 0 = 0 := by
      rw [congrFun hc 0,Pi.smul_apply,smul_eq_mul,show wipe 0 v 0 = 0 from ite_eq_left rfl,
        mul_zero]
    have he := shift_diff (coeff Q 0) (d+1) 0 v
    change Term Q v 0 - Term Q (wipe 0 v) 0 = _ at he
    rwa [hz,sub_zero] at he
  funext a
  apply extend_off 0 (f := fun v => Term Q v a)
    (g := fun v => factorTerm F j p d v * v a)
    (block_continuous _ _) ((block_continuous _ _).mul (continuous_apply a)) _ w
  intro v hv
  obtain ⟨c,hc⟩ := hr v
  have e : c = factorTerm F j p d v :=
    mul_right_cancel₀ hv ((congrFun hc 0).symm.trans (first v))
  exact (congrFun hc a).trans (congrArg (· * v a) e)

theorem k2_factor (hM : 0 ≤ M)
    (hr : ∀ d (v : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) v = c • v)
    (hc : ∀ d a, ‖blocks F j p d a‖ ≤ M^(d+1)) (hw : w ∈ smallVector M r) :
    seriesMap F j p w = seriesFactor F j p w • w := by
  have h := (factor_summable hM hc hw).hasSum.smul_const w
  rw [seriesMap,seriesFactor,add_smul,one_smul,← h.tsum_eq]
  exact congrArg (w + ·) (tsum_congr fun d => k2_term (hr d) w)

theorem k2_tail (hM : 0 ≤ M)
    (hr : ∀ d (v : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) v = c • v)
    (hc : ∀ d a, ‖blocks F j p d a‖ ≤ M^(d+1)) (hw : w ∈ smallVector M r) (m : ℕ) :
    ‖seriesMap F j p w - truncated F m j p w‖ ≤
      2 * 2^r * (2*M)^(m+1) * ‖w‖^(m+2) := by
  have he : truncated F m j p w =
      (1 + ∑ d ∈ Finset.range m, factorTerm F j p d w) • w := by
    funext a
    rw [truncated,part_apply,Pi.smul_apply,smul_eq_mul,add_mul,one_mul,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun d _ => congrFun (k2_term (hr d) w) a
  rw [k2_factor hM hr hc hw,he,← sub_smul,seriesFactor,
    ← (factor_summable hM hc hw).sum_add_tsum_nat_add m,add_sub_add_left_eq_sub,
    add_sub_cancel_left,norm_smul]
  exact (mul_le_mul_of_nonneg_right (factor_tail hM hc hw m) (norm_nonneg _)).trans_eq
    (by rw [pow_succ ‖w‖ (m+1),mul_assoc])

end
end KT3.CI
#print axioms KT3.CI.k2_term
#print axioms KT3.CI.k2_factor
#print axioms KT3.CI.k2_tail
