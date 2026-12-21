import JetCoordinateRing
import JetCoordBound
import JetCoordDivide

/-! # The normal order estimate is equivalent to ideal membership -/
open Filter Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace KT3.Jet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {x : E} {d : ℕ}


theorem erase_coord [DecidableEq ι] (i : ι) {g : E × (ι → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g (x,0))
    (h : g =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ d)) :
    let r := fun q : E × (ι → ℂ) => (q.1,Function.update q.2 i 0)
    AnalyticAt ℂ r (x,0) ∧ r (x,0) = (x,0) ∧ AnalyticAt ℂ (g ∘ r) (x,0) ∧
      (g ∘ r) =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ d) := by
  intro r
  have hw (j : ι) : AnalyticAt ℂ (fun q : E × (ι → ℂ) => q.2 j) (x,0) :=
    (analyticAt_pi_iff (f := fun j (q : E × (ι → ℂ)) => q.2 j)).mp analyticAt_snd j
  have hr : AnalyticAt ℂ r (x,0) := by
    refine analyticAt_fst.prod ?_
    apply (analyticAt_pi_iff
      (f := fun j (q : E × (ι → ℂ)) => Function.update q.2 i 0 j)).mpr
    intro j
    by_cases he : j = i
    · subst j
      simp only [Function.update_self]
      exact analyticAt_const
    · simp only [Function.update_of_ne he]
      exact hw j
  have e : r (x,0) = (x,0) := by
    refine Prod.ext rfl ?_
    funext j
    change Function.update (0 : ι → ℂ) i 0 j = 0
    by_cases hj : j = i
    · rw [hj,Function.update_self]
    · exact Function.update_of_ne hj _ _
  have ht : Tendsto r (𝓝 (x,0)) (𝓝 (x,0)) := by simpa only [e] using hr.continuousAt.tendsto
  refine ⟨hr,e,hg.comp_of_eq hr e,(h.comp_tendsto ht).trans (IsBigO.of_bound 1 ?_)⟩
  filter_upwards with q
  simp only [Function.comp_apply,one_mul,norm_pow,norm_norm]
  change ‖Function.update q.2 i 0‖ ^ d ≤ ‖q.2‖ ^ d
  refine pow_le_pow_left₀ (norm_nonneg (Function.update q.2 i 0)) ?_ d
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change ‖Function.update q.2 i 0 j‖ ≤ ‖q.2‖
  by_cases he : j = i
  · rw [he,Function.update_self,norm_zero]
    exact norm_nonneg _
  rw [Function.update_of_ne he]
  exact norm_le_pi_norm _ _

variable [FiniteDimensional ℂ E]

theorem coordinate_order {g : E × (ι → ℂ) → ℂ} (hg : AnalyticAt ℂ g (x,0))
    (h : g =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ d)) : germ hg ∈ normalIdeal x ι ^ d := by
  classical
  induction d generalizing g with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ d ih =>
    have step (S : Finset ι) {f : E × (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f (x,0))
        (ho : f =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ (d+1)))
        (hz : ∀ᶠ q in 𝓝 (x,(0 : ι → ℂ)), (∀ j ∈ S, q.2 j = 0) → f q = 0) :
        germ hf ∈ normalIdeal x ι ^ (d+1) := by
      induction S using Finset.induction_on generalizing f with
      | empty =>
        have eq : germ hf = 0 := by
          change germ hf = germ (f := fun _ => (0 : ℂ)) analyticAt_const
          exact germ_eq.mpr (hz.mono fun _ hq => hq (by simp))
        rw [eq]
        exact Ideal.zero_mem _
      | @insert i S hnot hs =>
        let r (q : E × (ι → ℂ)) := (q.1,Function.update q.2 i 0)
        obtain ⟨hr,er,hg',ho'⟩ := erase_coord i hf ho
        have ht : Tendsto r (𝓝 (x,0)) (𝓝 (x,0)) := by
          change r (x,0) = (x,0) at er
          change AnalyticAt ℂ r (x,0) at hr
          simpa only [er] using hr.continuousAt.tendsto
        have hz' : ∀ᶠ q in 𝓝 (x,(0 : ι → ℂ)), (∀ j ∈ S, q.2 j = 0) → f (r q) = 0 := by
          filter_upwards [ht.eventually hz] with q hq hS
          apply hq
          intro j hj
          change Function.update q.2 i 0 j = 0
          rcases Finset.mem_insert.mp hj with he|he
          · rw [he,Function.update_self]
          · rw [Function.update_of_ne (show j ≠ i from fun h => hnot (h ▸ he))]
            exact hS j he
        have hrest := hs hg' ho' hz'
        obtain ⟨b,hb,he⟩ := split_coord hf i
        have hbound := coord_bound hb i ((ho.sub ho').congr' he EventuallyEq.rfl)
        have hi : germ (coordinate_regular x i) ∈ normalIdeal x ι :=
          Ideal.subset_span ⟨i,rfl⟩
        have eq : germ hf - germ hg' = germ (coordinate_regular x i) * germ hb :=
          germ_eq (hf := hf.sub hg') (hg := (coordinate_regular x i).mul hb) |>.mpr he
        rw [← sub_add_cancel (germ hf) (germ hg'),eq]
        refine (normalIdeal x ι ^ (d+1)).add_mem ?_ hrest
        rw [pow_succ']
        exact Ideal.mul_mem_mul hi (ih hb hbound)
    apply step Finset.univ hg h
    obtain ⟨C,hC⟩ := h.bound
    filter_upwards [hC] with q hq hzero
    have eq : q.2 = 0 := funext fun i => hzero i (Finset.mem_univ _)
    rw [eq,norm_zero,zero_pow (Nat.succ_ne_zero _),norm_zero,mul_zero] at hq
    exact norm_le_zero_iff.mp hq

theorem normal_ideal_iff {g : E × (ι → ℂ) → ℂ} (hg : AnalyticAt ℂ g (x,0)) (d : ℕ) :
    germ hg ∈ normalIdeal x ι ^ d ↔ g =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ d) :=
  ⟨fun h => (level_iff hg).mp (ideal_le_level x ι d h),coordinate_order hg⟩

end KT3.Jet
end
#print axioms KT3.Jet.erase_coord
#print axioms KT3.Jet.coordinate_order
#print axioms KT3.Jet.normal_ideal_iff
