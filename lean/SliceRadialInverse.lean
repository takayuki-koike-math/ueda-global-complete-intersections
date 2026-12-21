import SliceRadialLeading

/-! # Inverting a finite jet which preserves a hyperplane

We compose the polynomial with the forward Taylor polynomial. Along a
ray in the hyperplane, this composite is the identity up to the first
neglected order. Subtracting lower terms and taking a limit proves
preservation for the next homogeneous term of the inverse.
-/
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

namespace Radial
open KT3.JetEquations
variable {Y : TopCat.{0}} {A : Atlas Y} {p : Y} {V : Opens Y}
    {ι : Type} [Fintype ι] {d : ℕ} {u : PatchMap ι Y}

theorem tangent_scaled (hu : Tangent A V u) (hp : p ∈ V) (b : ι → ℂ) :
    Scaled (fun t => u p (t • b)) b := by
  have h : HasDerivAt (fun t : ℂ => t • b) b 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const b
  have hd := (hu p hp).2.2
  rw [← zero_smul ℂ b] at hd
  have ht := (hd.comp_hasDerivAt 0 h).tendsto_slope_zero
  simpa only [Scaled,Function.comp_apply,zero_add,zero_smul,(hu p hp).2.1,
    sub_zero,ContinuousLinearMap.id_apply] using ht

theorem lead_close {f g : (ι → ℂ) → ι → ℂ} (h : Close f g (d+1)) (b : ι → ℂ) :
    Leading (fun t => f (t • b) - g (t • b)) d 0 := by
  unfold Close at h
  have ht : Tendsto Prod.snd (𝓝 ((0 : ℂ),(0 : ι → ℂ))) (𝓝 0) := continuousAt_snd.tendsto
  exact leading_error (d := d) (g := fun q : ℂ × (ι → ℂ) => f q.2 - g q.2)
    (h.comp_tendsto ht) tendsto_const_nhds (scaled_line b)

variable [Nonempty ι]

theorem inverse_term (L : (ι → ℂ) →L[ℂ] ℂ) (hu : Tangent A V u)
    (hp : p ∈ V) (B : Blocks ι)
    (ha : AnalyticAt ℂ (part B (d+1)) 0)
    (hi : ∀ᶠ z in 𝓝 (0 : ι → ℂ), part B (d+1) (u p z) = z)
    (hf : ∀ e, e < d+1 → ∀ b, L b = 0 → L (Term (coeffAt u p e) b) = 0)
    (prev : ∀ e, e < d → ∀ b, L b = 0 → L (Term (B e) b) = 0)
    (b : ι → ℂ) (hb : L b = 0) : L (Term (B d) b) = 0 := by
  let g := fun y => part (coeffAt u y) (d+1)
  have hg : Tangent A V g :=
    part_tangent (b := fun y => coeffAt u y) (d+1) (fun _ hy => coeff_good hu hy)
  have hc := (coeff_fixed hu hp (d+1)).symm.left (tangent_limit hg hp) (tangent_limit hu hp) ha
  have hz := lead_close hc b
  have ht := leading_term (tendsto_const_nhds (x := B d)) (tangent_scaled hg hp b)
  have he := lead_zero L (ht.sub hz) (by
    filter_upwards [(scaled_line b).tendsto_zero.eventually hi] with t h
    have hx : L (t • b) = 0 := by rw [map_smul,hb,smul_zero]
    have hm : L (g p (t • b)) = 0 := part_zero L _ hf _ hx
    change L (Term (B d) (g p (t • b)) -
      (part B (d+1) (g p (t • b)) - part B (d+1) (u p (t • b)))) = 0
    rw [h,part_succ,map_sub,map_sub,map_add,part_zero L B prev _ hm,hx,zero_add,sub_zero,sub_self])
  rwa [sub_zero] at he

end Radial
end
end KT3.CI

#print axioms KT3.CI.Radial.tangent_scaled
#print axioms KT3.CI.Radial.lead_close
#print axioms KT3.CI.Radial.inverse_term
