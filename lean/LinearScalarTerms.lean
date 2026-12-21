import SliceConvergence

/-! # Convergence of the homogeneous jet expansion of the inverse on each fiber -/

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
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}



open KT3.NormalExpansion KT3.JetEquations

theorem sums_higher {ι : Type} [Fintype ι] {f : ℂ × W ι → ℂ}
    (ha : AnalyticAt ℂ (fun z => f (0,z)) 0)
    (hz : f (0,0) = 0) (hd : fderiv ℂ (fun z => f (0,z)) 0 = 0) :
    ∀ᶠ z in 𝓝 (0 : W ι), HasSum (fun d => block (normalCoeff f 0) (d+2) z) (f (0,z)) := by
  have hp := has_series (f := f) (x := 0) ha
  filter_upwards [hp.eventually_hasSum] with z h
  have h₀ : HasSum (fun k => block (normalCoeff f 0) k z) (f (0,z)) := by
    rw [zero_add] at h
    simpa only [normalCoeff,block_coefficients] using h
  have e : ∑ i ∈ Finset.range 2, block (normalCoeff f 0) i z = 0 := by
    have he := truncation_eq (f := f) (x := 0) ha 0 z
    rw [hz,hd,zero_apply,zero_add,Finset.range_zero,Finset.sum_empty,zero_add,zero_add] at he
    exact he
  have h₂ := (hasSum_nat_add_iff' 2).mpr h₀
  rw [e,sub_zero] at h₂
  exact h₂

theorem sums_terms {ι : Type} [Fintype ι] {a : PatchMap ι Y} {V : Opens Y}
    (h : Tangent A V a) (hp : p ∈ V) (l : ι) :
    ∀ᶠ z in 𝓝 (0 : ι → ℂ),
      HasSum (fun d => Term (coeffAt a p d) z l) (a p z l - z l) := by
  let g (q : ℂ × (ι → ℂ)) := a p q.2 - q.2
  let f (q : ℂ × W ι) := inCoordinates g q l
  have ha : AnalyticAt ℂ g (0,0) :=
    ((tangent_slice h hp).comp (f := Prod.snd) analyticAt_snd).sub analyticAt_snd
  have hg : g (0,0) = 0 := by simp [g,(h p hp).2.1]
  have hd : HasFDerivAt (fun z => g (0,z)) (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) 0 := by
    have e := (h p hp).2.2.sub (hasFDerivAt_id (𝕜 := ℂ) (0 : ι → ℂ))
    rw [sub_self] at e
    exact e
  have hf : AnalyticAt ℂ (fun z => f (0,z)) 0 :=
    (inCoordinates_analytic ha l).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨hz,hd'⟩ := inCoordinates_zero (x := (0:ℂ)) (g := g) hg hd l
  have ht : Tendsto (coordinates ι).symm (𝓝 0) (𝓝 0) := by
    simpa using (coordinates ι).symm.continuous.tendsto 0
  filter_upwards [ht.eventually (sums_higher (f := f) hf hz hd')] with z he
  refine he.congr_fun fun d => ?_
  exact terms_apply (inCoordinates g) 0 d l ((coordinates ι).symm z)

end
end KT3.CI
#print axioms KT3.CI.sums_higher
#print axioms KT3.CI.sums_terms
