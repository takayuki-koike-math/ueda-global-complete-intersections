import SliceConvergence

/-! # Bounds on homogeneous blocks in the sup norm -/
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
set_option maxHeartbeats 1800000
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


variable {d : ℕ}

theorem block_sup {M : ℝ} (hM : 0 ≤ M) {a : (Fin (r+1) → ℕ) → ℂ}
    (ha : ∀ k ∈ indices (Fin (r+1)) d, ‖a k‖ ≤ M^d) (w : H (r+1)) :
    ‖block a d (WithLp.toLp 2 w)‖ ≤ 2^r * (2*M*‖w‖)^d := by
  have hm (k : Fin (r+1) → ℕ) (hk : k ∈ indices (Fin (r+1)) d) :
      ‖a k * mono k (WithLp.toLp 2 w)‖ ≤ M^d * ‖w‖^d := by
    rw [norm_mul]
    refine mul_le_mul (ha k hk) ?_ (norm_nonneg _) (pow_nonneg hM _)
    change ‖∏ l, w l ^ k l‖ ≤ _
    rw [norm_prod]
    calc
      _ ≤ ∏ l, ‖w‖ ^ k l := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ l) _
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum,mem_indices.mp hk]
  have hc : ((indices (Fin (r+1)) d).card : ℝ) ≤ 2^(r+d) := by
    rw [card_indices,Fintype.card_fin,show r+1+d-1 = r+d by omega]
    exact_mod_cast Nat.choose_le_two_pow (r+d) d
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hm).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow,mul_pow]
  ring

variable (F : Coefficients U (Fin (r+1)))

def factorTerm (j : J) (p : Y) (d : ℕ) (w : H (r+1)) : ℂ :=
  block (commonCoeff F j p d) (d+1) (WithLp.toLp 2 w)

def seriesFactor (j : J) (p : Y) (w : H (r+1)) : ℂ :=
  1 + ∑' d, factorTerm F j p d w

def seriesMap (j : J) : PatchMap (Fin (r+1)) Y :=
  fun p w => w + ∑' d, Term (blocks F j p d) w

theorem factorTerm_sup {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ a, ‖blocks F j p d a‖ ≤ M^(d+1)) (w : H (r+1)) :
    ‖factorTerm F j p d w‖ ≤ 2^r * (2*M*‖w‖)^(d+1) := by
  refine block_sup hM ?_ _
  intro k hk
  simp only [commonCoeff,coeff,dite_eq_left (Radial.shift_mem 0 hk)]
  exact hc _

theorem factorTerm_zero (j : J) (p : Y) (d : ℕ) :
    factorTerm F j p d 0 = 0 := by
  have he := block_smul (commonCoeff F j p d) (d+1) (0 : ℂ) (0 : W (Fin (r+1)))
  rw [zero_smul,zero_pow (Nat.succ_ne_zero _),zero_mul] at he
  exact he

theorem seriesFactor_zero (j : J) (p : Y) : seriesFactor F j p 0 = 1 := by
  simp only [seriesFactor,factorTerm_zero,tsum_zero,add_zero]

end
end KT3.CI
#print axioms KT3.CI.block_sup
#print axioms KT3.CI.factorTerm_sup
#print axioms KT3.CI.factorTerm_zero
#print axioms KT3.CI.seriesFactor_zero
