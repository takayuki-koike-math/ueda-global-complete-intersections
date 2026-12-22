import K2AlignPost

/-! # Leading order and coefficients of a parallel change -/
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



omit [Fintype ι] in
theorem Leading.lower {f : ℂ → ι → ℂ} {w : ι → ℂ} (h : Leading f d w)
    {e : ℕ} (he : e < d) : Leading f e 0 := by
  have ht : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt he
  have h₀ := (ht.pow (k+1)).smul h
  rw [zero_pow (by omega),zero_smul] at h₀
  apply h₀.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [smul_smul,show d+2 = e+2+(k+1) by omega,pow_add t (e+2) (k+1),mul_inv_rev,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht),one_mul]

theorem Term.sub (f g : Entries ι d → ℂ) (z : ι → ℂ) :
    Term (f-g) z = Term f z - Term g z := by
  funext l
  simp only [Term,homogeneous,block,Pi.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k hk => by
    simp only [coeff,dite_eq_left hk,Pi.sub_apply,sub_mul]

variable [Nonempty ι]

theorem term_injective {f g : Entries ι d → ℂ} (h : ∀ z, Term f z = Term g z) : f = g := by
  apply homogeneous_injective
  funext l z
  exact congrFun (h ((NormalExpansion.coordinates ι) z)) l

theorem coeff_of_leading (hx : Tangent A V x) (hy : Tangent A V y) (hp : p ∈ V)
    {h : Entries ι d → ℂ}
    (lead : ∀ z, Leading (fun t => x p (t • z) - y p (t • z)) d (Term h z)) :
    (∀ e, e < d → coeffAt x p e = coeffAt y p e) ∧ coeffAt x p d - coeffAt y p d = h := by
  have lower : ∀ e, e < d → coeffAt x p e = coeffAt y p e := by
    intro e
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro he
      apply term_injective
      intro z
      have hl := KT3.CI.Radial.lead_part hx hp e (y := fun _ => p)
        tendsto_const_nhds (scaled_line z)
      have hr := KT3.CI.Radial.lead_part hy hp e (y := fun _ => p)
        tendsto_const_nhds (scaled_line z)
      have eq : part (coeffAt x p) e = part (coeffAt y p) e :=
        part_congr (fun k hk => ih k hk (hk.trans he))
      apply sub_eq_zero.mp
      refine (hl.sub hr).unique (((lead z).lower he).congr ?_)
      filter_upwards with t
      rw [eq,sub_sub_sub_cancel_right]
  refine ⟨lower,term_injective ?_⟩
  intro z
  rw [Term.sub]
  have hl := KT3.CI.Radial.lead_part hx hp d (y := fun _ => p)
    tendsto_const_nhds (scaled_line z)
  have hr := KT3.CI.Radial.lead_part hy hp d (y := fun _ => p)
    tendsto_const_nhds (scaled_line z)
  refine (hl.sub hr).unique ((lead z).congr ?_)
  filter_upwards with t
  rw [part_congr lower,sub_sub_sub_cancel_right]

variable {H : J → Y → Entries ι d → ℂ}

theorem shift_coeff (hu : OfType A B m u) (h : ParallelJet N H) (hp : p ∈ U j) :
    (∀ e, e < d → coeffAt (shift u H j) p e = coeffAt (u j) p e) ∧
      coeffAt (shift u H j) p d = coeffAt (u j) p d + H j p := by
  have lead (z : ι → ℂ) : Leading
      (fun t => shift u H j p (t • z) - u j p (t • z)) d (Term (H j p) z) := by
    refine (leading_term (tendsto_const_nhds (x := H j p))
      (KT3.CI.Radial.tangent_scaled (hu.tangent j) hp z)).congr ?_
    filter_upwards with t
    rw [shift,post,add_sub_cancel_left]
  obtain ⟨he,hd⟩ := coeff_of_leading ((hu.shift_by h).tangent j) (hu.tangent j) hp lead
  exact ⟨he,by rw [← hd]; abel⟩

end
end KT3.VectorJet
#print axioms KT3.VectorJet.Leading.lower
#print axioms KT3.VectorJet.Term.sub
#print axioms KT3.VectorJet.term_injective
#print axioms KT3.VectorJet.coeff_of_leading
#print axioms KT3.VectorJet.shift_coeff
