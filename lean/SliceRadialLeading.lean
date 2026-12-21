import CIFormal
import JetVectorForward

/-! # Restricting the first surviving normal term to a hyperplane

A linear functional suffices to test tangency to a fixed hyperplane.
After applying it, one may discard all lower-order terms which preserve
the hyperplane, even at a moving base point.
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
    {ι : Type} [Fintype ι] {d m : ℕ}
    {u : PatchMap ι Y} (L : (ι → ℂ) →L[ℂ] ℂ)

theorem part_zero (B : Blocks ι) (h : ∀ e, e < m → ∀ b, L b = 0 → L (Term (B e) b) = 0)
    (b : ι → ℂ) (hb : L b = 0) : L (part B m b) = 0 := by
  induction m with
  | zero =>
    have eq : part B 0 b = b := by funext l; simp [part_apply]
    rwa [eq]
  | succ m ih =>
    rw [part_succ,map_add,ih (fun e he => h e (Nat.lt_succ_of_lt he)),
      h m (Nat.lt_succ_self _) b hb,add_zero]

theorem term_scale (B : Entries ι d → ℂ) (b : ι → ℂ) (t : ℂ) :
    Term B (t • b) = t^(d+2) • Term B b := by
  funext l
  exact block_smul (coeff B l) (d+2) t (WithLp.toLp 2 b)

omit [Fintype ι] in
theorem lead_zero {z : ℂ → ι → ℂ} {b : ι → ℂ} (hz : Leading z d b)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), L (z t) = 0) : L b = 0 := by
  refine tendsto_nhds_unique ((L.continuous.continuousAt.tendsto.comp hz).congr'
    (f₂ := fun _ => (0 : ℂ)) ?_) tendsto_const_nhds
  filter_upwards [he] with t ht
  simp only [Function.comp_apply,map_smul,ht,smul_zero]

variable [Nonempty ι]

theorem term_good (hu : Tangent A V u) (hp : p ∈ V) (d : ℕ) (b : ι → ℂ) :
    A.Good (fun y => L (Term (coeffAt u y d) b)) p := by
  let c := (A.chart p).e
  have h : A.Good (fun y => Term (coeffAt u y d) b) p := by
    apply (analyticAt_pi_iff (f := fun l z => Term (coeffAt u (c.symm z) d) b l)).mpr
    intro l
    refine Finset.analyticAt_fun_sum (indices ι (d+2))
      (f := fun k z => coeff (coeffAt u (c.symm z) d) l k * mono k (WithLp.toLp 2 b)) ?_
    intro k hk
    simp only [coeff,dite_eq_left hk]
    exact AnalyticAt.mul (coeff_good hu hp d (l,⟨k,hk⟩)) analyticAt_const
  exact (L.analyticAt _).comp (f := fun z => Term (coeffAt u (c.symm z) d) b) h

theorem lead_part (hu : Tangent A V u) (hp : p ∈ V) (d : ℕ)
    {y : ℂ → Y} {z : ℂ → ι → ℂ} {b : ι → ℂ}
    (hy : Tendsto y (𝓝[≠] 0) (𝓝 p)) (hz : Scaled z b) :
    Leading (fun t => u (y t) (z t) - part (coeffAt u (y t)) d (z t)) d
      (Term (coeffAt u p d) b) := by
  have h₀ := leading_error (d := d) (coeff_expansion hu hp (d+1)) hy hz
  have h₁ : Tendsto (fun t => coeffAt u (y t) d) (𝓝[≠] 0) (𝓝 (coeffAt u p d)) :=
    tendsto_pi_nhds.mpr fun l => ((coeff_good hu hp d l).continuousAt.tendsto.comp hy)
  have ht := h₀.add (leading_term h₁ hz)
  rw [zero_add] at ht
  apply ht.congr
  filter_upwards with t
  rw [part_succ]
  abel

end Radial

end
end KT3.CI

#print axioms KT3.CI.Radial.part_zero
#print axioms KT3.CI.Radial.term_scale
#print axioms KT3.CI.Radial.lead_zero
#print axioms KT3.CI.Radial.term_good
#print axioms KT3.CI.Radial.lead_part
