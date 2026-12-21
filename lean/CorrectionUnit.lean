import CorrectionNeighborhood

/-! # The corrected coordinates are local generators of the same ideal -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)


def unitRatio (w u : ℂ) : ℂ := if u = 0 then 1 else w / u

theorem ratio_at_zero {f : Site U → ℕ → ℂ} {C ρ : ℝ} {idx : H (n+1) → Site U}
    {z : H (n+1)} {w u : H (n+1) → ℂ}
    (hC : 0 < C) (hρ : 0 < ρ) (he : UniformEstimate f C ρ)
    (hw : AnalyticAt ℂ w z) (hu : Solution z idx f w u) :
    AnalyticAt ℂ (fun x => unitRatio (w x) (u x)) z := by
  have hb : (fun x => w x - u x) =O[𝓝 z] (fun x => u x ^ 2) := by
    obtain ⟨K,ht⟩ := he.tail_bound hC hρ hu.analytic.continuousAt hu.zero 0
    refine IsBigO.of_bound K ?_
    filter_upwards [hu.equation,ht] with x hx h
    rw [← hx,add_sub_cancel_left,norm_pow]
    simpa only [Finset.range_zero,Finset.sum_empty,sub_zero] using h (idx x)
  obtain ⟨g,hg,heq⟩ := LaurentDivide.factor_of_power (hw.sub hu.analytic) hu.analytic hb
  have ha : AnalyticAt ℂ (fun x => 1 + u x * g x) z :=
    analyticAt_const.add (hu.analytic.mul hg)
  apply ha.congr
  filter_upwards [heq] with x hx
  by_cases hz : u x = 0
  · simp [unitRatio,hz]
  rw [unitRatio,ite_eq_right hz,eq_div_iff hz]
  change w x - u x = u x ^ 2 * g x at hx
  linear_combination -hx

variable (f : Site U → ℕ → ℂ)

def generatorUnit (j : J) (x : X) := unitRatio (P.w j x) (P.corrected f j x)

theorem generator_on {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (he : UniformEstimate f C ρ)
    (hf : P.FiniteSystem f N) {x : X} (hx : x ∈ P.W j)
    (ha : AX.Good (P.corrected f j) x)
    (hz : P.corrected f j x = 0 ↔ x ∈ Set.range i.val.base)
    (hw : P.w j x = 0 ↔ x ∈ Set.range i.val.base) :
    AX.Good (P.generatorUnit f j) x ∧ P.generatorUnit f j x ≠ 0 ∧
      P.w j x = P.generatorUnit f j x * P.corrected f j x ∧
      (x ∈ Set.range i.val.base → P.generatorUnit f j x = 1) := by
  by_cases ht : x ∈ Set.range i.val.base
  · obtain ⟨y,rfl⟩ := ht
    have hj := (P.trace j y).mp hx
    have hs := P.corrected_solution f hC hρ he hf hj hj
    refine ⟨(Atlas.good_iff (P.ambient j) (P.inside hj)).mpr
      (ratio_at_zero hC hρ he (P.variable_hol hj hj) hs),?_⟩
    simp [generatorUnit,unitRatio,hz.mpr ⟨y,rfl⟩,hw.mpr ⟨y,rfl⟩]
  · have hn := mt hz.mp ht
    have hm := mt hw.mp ht
    refine ⟨?_,by simp [generatorUnit,unitRatio,hn,hm],by
      rw [generatorUnit,unitRatio,ite_eq_right hn,div_mul_cancel₀ _ hn],fun h => (ht h).elim⟩
    have hg : AX.Good (P.w j) x := Atlas.extend_good (eqn (P.frame j)) hx
    have hc := Atlas.good_iff (P.ambient j) (P.src j hx) (u := P.w j)
    have hd := (Atlas.good_iff (P.ambient j) (P.src j hx)).mp ha
    have hne : (P.corrected f j ∘ (P.c j).symm) (P.c j x) ≠ 0 := by
      rwa [Function.comp_apply,(P.c j).left_inv (P.src j hx)]
    have hq : AX.Good (fun z => P.w j z / P.corrected f j z) x :=
      (Atlas.good_iff (P.ambient j) (P.src j hx)).mpr ((hc.mp hg).div hd hne)
    apply hq.congr
    filter_upwards [ha.continuousAt.eventually_ne hn] with z h
    exact (ite_eq_right h).symm

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ratio_at_zero
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.generator_on
