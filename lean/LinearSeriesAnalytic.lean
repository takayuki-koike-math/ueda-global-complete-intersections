import LinearSeriesBound
import ANNS.ChapterIII.FiberProductSeries

/-! # Holomorphy of the common factor in base and normal variables -/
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
set_option maxHeartbeats 240000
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


variable {F : Coefficients U (Fin (r+1))} {O : Opens Y} {M : ℝ}

def smallVector (M : ℝ) (r : ℕ) : Set (H (r+1)) := {w | 2*M*‖w‖ < 1/2}

theorem smallVector_open (M : ℝ) (r : ℕ) : IsOpen (smallVector M r) :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

theorem smallVector_zero (M : ℝ) (r : ℕ) : 0 ∈ smallVector M r := by
  change 2*M*‖(0 : H (r+1))‖ < 1/2
  rw [norm_zero,mul_zero]
  norm_num

theorem factorTerm_analytic (hf : Holomorphic A F) (j : J) (p : Y) (d : ℕ)
    (z : H (A.chart p).dim × H (r+1)) (hz : z.1 ∈ window A (U j) p) :
    AnalyticAt ℂ (fun x : H (A.chart p).dim × H (r+1) =>
      factorTerm F j ((A.chart p).e.symm x.1) d x.2) z := by
  let f (k : Fin (r+1) → ℕ) (x : H (A.chart p).dim × H (r+1)) :=
    commonCoeff F j ((A.chart p).e.symm x.1) d k * (∏ a, x.2 a ^ k a)
  change AnalyticAt ℂ (fun x => ∑ k ∈ indices (Fin (r+1)) (d+1), f k x) z
  refine Finset.analyticAt_fun_sum (f := f) (indices (Fin (r+1)) (d+1)) ?_
  intro k hk
  have hg := Atlas.good_coords (A.admits_chart p) (U := (U j : Set Y))
    (f := fun y => commonCoeff F j y d k) (fun _ h => commonCoeff_good hf h d k hk)
  have hb : AnalyticAt ℂ (fun x : H (A.chart p).dim × H (r+1) =>
      commonCoeff F j ((A.chart p).e.symm x.1) d k) z :=
    (hg z.1 hz).comp_of_eq analyticAt_fst rfl
  refine hb.mul (Finset.analyticAt_fun_prod Finset.univ
    (f := fun a (x : H (A.chart p).dim × H (r+1)) => (x.2 a)^(k a)) ?_)
  intro a _
  have he : AnalyticAt ℂ (fun x : H (A.chart p).dim × H (r+1) => x.2 a) z :=
    (analyticAt_pi_iff (f := fun i (x : H (A.chart p).dim × H (r+1)) => x.2 i)).mp analyticAt_snd a
  exact he.pow _

theorem factorTerm_geometric (hM : 0 ≤ M) {d : ℕ} {w : H (r+1)}
    (hc : ∀ a, ‖blocks F j p d a‖ ≤ M^(d+1)) (hw : w ∈ smallVector M r) :
    ‖factorTerm F j p d w‖ ≤ 2^r * (1/2:ℝ)^(d+1) := by
  refine (factorTerm_sup F hM hc w).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (le_of_lt hw) _

theorem factor_geometric (r : ℕ) : Summable (fun d : ℕ => 2^r * (1/2:ℝ)^(d+1)) :=
  ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num))).mul_left _

theorem seriesFactor_analytic (hf : Holomorphic A F) (hM : 0 ≤ M)
    (ho : O ≤ U j) (hp : p ∈ O)
    (hc : ∀ y ∈ O, ∀ d a, ‖blocks F j y d a‖ ≤ M^(d+1)) :
    AnalyticAt ℂ (fun z : H (A.chart p).dim × H (r+1) =>
      seriesFactor F j ((A.chart p).e.symm z.1) z.2) ((A.chart p).e p,0) := by
  let L := H (A.chart p).dim × H (r+1)
  let V := window A O p ×ˢ smallVector M r
  have hv : IsOpen V := (window_open A O p).prod (smallVector_open M r)
  let f (d : ℕ) (z : L) := factorTerm F j ((A.chart p).e.symm z.1) d z.2
  have hd (d : ℕ) : DifferentiableOn ℂ (f d) V := fun z hz =>
    (factorTerm_analytic hf j p d z ⟨hz.1.1,ho hz.1.2⟩).differentiableAt.differentiableWithinAt
  have hb (d : ℕ) (z : L) (hz : z ∈ V) : ‖f d z‖ ≤ 2^r * (1/2:ℝ)^(d+1) :=
    factorTerm_geometric hM (hc _ hz.1.2 d) hz.2
  let := FiniteDimensional.proper ℂ L
  have ha : AnalyticOnNhd ℂ (fun z => ∑' d, f d z) V := by
    apply Oka.Cauchy.analyticOnNhd_of_differentiableOn hv
    exact (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv hv
      (fun _ => DifferentiableOn.fun_sum (fun j _ => hd j))
      (tendstoUniformlyOn_tsum_nat (f := f) (factor_geometric r) hb).tendstoLocallyUniformlyOn).1
  exact analyticAt_const.add (ha _ ⟨window_mem A hp,smallVector_zero M r⟩)

end
end KT3.CI
#print axioms KT3.CI.smallVector_open
#print axioms KT3.CI.smallVector_zero
#print axioms KT3.CI.factorTerm_analytic
#print axioms KT3.CI.factorTerm_geometric
#print axioms KT3.CI.factor_geometric
#print axioms KT3.CI.seriesFactor_analytic
