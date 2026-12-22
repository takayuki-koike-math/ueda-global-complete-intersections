import SliceRadialFactor

/-! # The first surviving term of a finite inverse on a hyperplane -/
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

namespace Radial
variable {ι : Type} [Fintype ι] {d m : ℕ}

/-- Passing to a longer truncation preserves the order of contact. -/
theorem part_contact (B : Blocks ι) (h : d ≤ m) : Close (part B d) (part B m) d := by
  induction m, h using Nat.le_induction with
  | base =>
    unfold Close
    simp only [sub_self]
    exact isBigO_zero _ _
  | succ m hm ih =>
    refine ih.trans (Close.lower (m := m) (Close.symm ?_) hm)
    unfold Close
    apply isBigO_pi.mpr
    intro a
    apply IsBigO.of_bound (∑ k ∈ indices ι (m+2), ‖coeff (B m) a k‖)
    filter_upwards with z
    rw [part_succ,add_sub_cancel_left,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖∏ l, z l ^ k l‖ ≤ _
    rw [norm_prod,← mem_indices.mp hk]
    refine (Finset.prod_le_prod₀ (g := fun l => ‖z‖ ^ k l) (fun _ _ => norm_nonneg _)
      (fun l _ => ?_)).trans_eq (Finset.prod_pow_eq_pow_sum _ _ _)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ l) _

variable [Nonempty ι] {F : Coefficients U ι} {u : PatchMap ι Y}

/-- If the inverse series preserves a hyperplane through degree d+2, then
the forward term of degree d+2 does so too, provided lower terms do. -/
theorem forward_term (L : (ι → ℂ) →L[ℂ] ℂ) (hf : Holomorphic A F)
    (hu : Tangent A (U j) u) (hp : p ∈ U j) (hd : d < m)
    (hi : ∀ᶠ z in 𝓝 (0 : ι → ℂ), u p (truncated F m j p z) = z)
    (hF : ∀ e, e < d+1 → ∀ b, L b = 0 → L (Term (blocks F j p e) b) = 0)
    (prev : ∀ e, e < d → ∀ b, L b = 0 → L (Term (coeffAt u p e) b) = 0)
    (b : ι → ℂ) (hb : L b = 0) : L (Term (coeffAt u p d) b) = 0 := by
  have ht := trunc_tangent hf (d+1) j
  have hc := (part_contact (blocks F j p) (show d+1 ≤ m from hd)).left
    (tangent_limit ht hp) (tangent_limit (trunc_tangent hf m j) hp) (tangent_slice hu hp)
  have hz := lead_close hc b
  have hl := lead_part hu hp d tendsto_const_nhds (tangent_scaled ht hp b)
  have he := lead_zero L (hl.sub hz) (by
    filter_upwards [(scaled_line b).tendsto_zero.eventually hi] with t h
    have hx : L (t • b) = 0 := by rw [map_smul,hb,smul_zero]
    have hw : L (truncated F (d+1) j p (t • b)) = 0 := part_zero L _ hF _ hx
    change L (u p (truncated F (d+1) j p (t • b)) -
      part (coeffAt u p) d (truncated F (d+1) j p (t • b)) -
      (u p (truncated F (d+1) j p (t • b)) - u p (truncated F m j p (t • b)))) = 0
    rw [h,map_sub,map_sub,map_sub,part_zero L _ prev _ hw,hx,sub_self])
  rwa [sub_zero] at he

end Radial

end
end KT3.CI
#print axioms KT3.CI.Radial.part_contact
#print axioms KT3.CI.Radial.forward_term
