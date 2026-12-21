import JetVector

/-! # Holomorphic coefficient fields and the joint remainder in the given base charts -/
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
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}



open NormalExpansion
variable {u : PatchMap ι Y} {V : Opens Y}

def nonlinear (A : Atlas Y) (p : Y) (u : PatchMap ι Y) :=
  fun z : (ComplexTangent.H (A.chart p).dim) × (ι → ℂ) => localMap A p u z - z.2

omit [Nonempty ι] in
theorem nonlinear_analytic (h : Tangent A V u) (hp : p ∈ V) :
    AnalyticAt ℂ (nonlinear A p u) ((A.chart p).e p,0) :=
  AnalyticAt.sub (h p hp).1 analyticAt_snd

/- Reading the coefficient uses only the normal slice at the base point. -/
omit [Nonempty ι] in
theorem terms_local (A : Atlas Y) (u : PatchMap ι Y) (p : Y) (d : ℕ)
    (x : ComplexTangent.H (A.chart p).dim) :
    vectorTerms (nonlinear A p u) d x = coeffAt u ((A.chart p).e.symm x) d := rfl

theorem coeff_good (h : Tangent A V u) (hp : p ∈ V) (d : ℕ) (a : Entries ι d) :
    A.Good (fun y => coeffAt u y d a) p :=
  vectorTerms_analytic (nonlinear_analytic h hp) d a

omit [Nonempty ι] in
theorem nonlinear_zero (h : Tangent A V u) (hp : p ∈ V) :
    ∀ᶠ y in 𝓝 ((A.chart p).e p), nonlinear A p u (y,0) = 0 ∧
      HasFDerivAt (fun z => nonlinear A p u (y,z)) (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) 0 := by
  filter_upwards [((A.chart p).e.tendsto_symm (A.mem p)).eventually
    (V.isOpen.eventually_mem hp)] with y hy
  have h₁ := h _ hy
  refine ⟨by rw [nonlinear,localMap,h₁.2.1,sub_zero],?_⟩
  have hd := h₁.2.2.sub (hasFDerivAt_id (𝕜 := ℂ) (0 : ι → ℂ))
  rw [sub_self] at hd
  exact hd

omit [Nonempty ι] in
theorem residual_eq (A : Atlas Y) (u : PatchMap ι Y) (p : Y) (m : ℕ)
    (z : ComplexTangent.H (A.chart p).dim × (ι → ℂ)) :
    nonlinear A p u z - JetInverse.vectorCorrection (vectorTerms (nonlinear A p u)) m z =
      u ((A.chart p).e.symm z.1) z.2 - part (coeffAt u ((A.chart p).e.symm z.1)) m z.2 := by
  rcases z with ⟨y,v⟩
  funext l
  rw [Pi.sub_apply,Pi.sub_apply,JetInverse.vectorCorrection_apply,part_apply]
  simp only [terms_local,nonlinear,localMap,Pi.sub_apply,sub_add_eq_sub_sub]

omit [Nonempty ι] in
theorem coeff_expansion (h : Tangent A V u) (hp : p ∈ V) (m : ℕ) :
    (fun z : Y × (ι → ℂ) => u z.1 z.2 - part (coeffAt u z.1) m z.2)
      =O[𝓝 (p,0)] (fun z => ‖z.2‖ ^ (m+2)) := by
  have ht : Tendsto (fun z : Y × (ι → ℂ) => ((A.chart p).e z.1,z.2))
      (𝓝 (p,0)) (𝓝 ((A.chart p).e p,0)) :=
    (((A.chart p).e.continuousAt (A.mem p)).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  have he := vector_expansion (nonlinear_analytic h hp) (nonlinear_zero h hp) m
  simp only [residual_eq] at he
  have hcomp := he.comp_tendsto ht
  refine hcomp.congr' ?_ EventuallyEq.rfl
  filter_upwards [continuousAt_fst.eventually ((A.chart p).e.eventually_left_inverse (A.mem p))]
    with z hz
  simp only [Function.comp_apply,hz]

omit [Nonempty ι] in
theorem coeff_fixed (h : Tangent A V u) (hp : p ∈ V) (m : ℕ) :
    Close (u p) (part (coeffAt u p) m) m := by
  have ht : Tendsto (fun v => (p,v)) (𝓝 (0 : ι → ℂ)) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he := (coeff_expansion h hp m).comp_tendsto ht
  unfold Close
  simpa only [Function.comp_def] using he

end
end KT3.VectorJet
#print axioms KT3.VectorJet.nonlinear_analytic
#print axioms KT3.VectorJet.terms_local
#print axioms KT3.VectorJet.coeff_good
#print axioms KT3.VectorJet.nonlinear_zero
#print axioms KT3.VectorJet.residual_eq
#print axioms KT3.VectorJet.coeff_expansion
#print axioms KT3.VectorJet.coeff_fixed
