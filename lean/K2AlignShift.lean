import K2AlignCoeff

/-! # The sign of a parallel change in the inverse series -/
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

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {B : Coordinates N ι} {u v a b : System J ι Y}
    {V : Opens Y} {x y : PatchMap ι Y}



theorem lead_post (hx : Tangent A V x) (hp : p ∈ V) (f : Entries ι d → ℂ) (z : ι → ℂ) :
    Leading (fun t => x p (post f (t • z)) - x p (t • z)) d (Term f z) := by
  have hd := (tangent_slice hx hp).hasStrictFDerivAt
  rw [(hx p hp).2.2.fderiv] at hd
  have ht := (scaled_line z).tendsto_zero
  have ht' := (post_analytic f).continuousAt.tendsto.comp ht
  rw [post_zero] at ht'
  have he := hd.isLittleO.comp_tendsto (ht'.prodMk_nhds ht)
  have hb : (fun t : ℂ => post f (t • z) - t • z) =O[𝓝[≠] 0] (fun t => t^(d+2)) := by
    refine IsBigO.of_bound ‖Term f z‖ ?_
    filter_upwards with t
    rw [post,add_sub_cancel_left,KT3.CI.Radial.term_scale,norm_smul,mul_comm]
  have ho : (fun t : ℂ => x p (post f (t • z)) - x p (t • z) - Term f (t • z))
      =o[𝓝[≠] 0] (fun t => t^(d+2)) := by
    simp only [Function.comp_def,ContinuousLinearMap.id_apply] at he
    have hh := he.trans_isBigO hb
    simpa only [post,add_sub_cancel_left] using hh
  have h₀ := ho.tendsto_inv_smul_nhds_zero
  have h₁ := leading_term (tendsto_const_nhds (x := f)) (scaled_line z)
  have hh := (show Leading _ d 0 from h₀).add h₁
  rw [zero_add] at hh
  exact hh.congr (Eventually.of_forall fun _ => sub_add_cancel _ _)

variable [Nonempty ι] {H : J → Y → Entries ι d → ℂ}

theorem shift_inverse_coeff (hu : OfType A B m u) (h : ParallelJet N H)
    (ha : Inverse A U u a) (hb : Inverse A U (shift u H) b) (hp : p ∈ U j) :
    (∀ e, e < d → coeffAt (b j) p e = coeffAt (a j) p e) ∧
      coeffAt (b j) p d = coeffAt (a j) p d - H j p := by
  have hd (z : ι → ℂ) :
      Leading (fun t => a j p (t • z) - b j p (t • z)) d (Term (H j p) z) := by
    have ht := (scaled_line z).tendsto_zero
    have he := (tangent_limit (ha j).1 hp).comp ht
    have hc := hb.swap (hu.shift_by h).tangent
    apply (lead_post (hb j).1 hp (H j p) z).congr
    filter_upwards [ht.eventually ((ha j).2 p hp),he.eventually ((hc j).2 p hp)] with t h₁ h₂
    have h₃ : b j p (post (H j p) (u j p (a j p (t • z)))) = a j p (t • z) := h₂.1
    rw [h₁.1] at h₃
    rw [h₃]
  obtain ⟨hl,he⟩ := coeff_of_leading (ha j).1 (hb j).1 hp hd
  exact ⟨fun e he => (hl e he).symm, by rw [← he]; abel⟩

end
end KT3.VectorJet
#print axioms KT3.VectorJet.lead_post
#print axioms KT3.VectorJet.shift_inverse_coeff
