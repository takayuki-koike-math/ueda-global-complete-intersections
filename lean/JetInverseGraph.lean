import ANNS.ChapterIII.HolomorphicImplicit

/-! # Holomorphic inversion of a finite polynomial along the zero section -/
namespace KT3.JetInverse
open ANNS.ChapterIII Filter
open scoped Topology Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {p : E}

/-- A perturbation of the identity in the fiber, with no constant or
linear terms at the base point, admits a local holomorphic inverse. -/
theorem implicit_perturbation {s : E → F} {g : E × F → F} (hs : AnalyticAt ℂ s p)
    (hs₀ : s p = 0) (hg : AnalyticAt ℂ g (p,0)) (hg₀ : g (p,0) = 0)
    (hd : HasFDerivAt (fun v => g (p,v)) (0 : F →L[ℂ] F) 0) :
    ∃ u : E → F, AnalyticAt ℂ u p ∧ u p = 0 ∧
      ∀ᶠ z in 𝓝 (p,(0 : F)), z.2 + g z = s z.1 ↔ u z.1 = z.2 := by
  let G (z : E × F) := z.2 + g z - s z.1
  have hG : AnalyticAt ℂ G (p,0) :=
    (analyticAt_snd.add hg).sub (hs.comp analyticAt_fst)
  have h0 : G (p,0) = 0 := by simp [G,hg₀,hs₀]
  have hder : HasFDerivAt (fun v => G (p,v)) (ContinuousLinearMap.id ℂ F) 0 := by
    simpa only [add_zero,G,Pi.add_apply,id_eq] using (((hasFDerivAt_id (𝕜 := ℂ) (0 : F)).add hd).sub_const (s p))
  have hi : Function.Injective (fderiv ℂ (fun v => G (p,v)) 0) := by
    rw [hder.fderiv]
    exact Function.injective_id
  obtain ⟨_,_,_,ha,_,hb,bi⟩ := Implicit.block_inverse univ_mem hG hi
  obtain ⟨U,V,u,h⟩ := Implicit.graph_of_block bi ha hb h0
  refine ⟨u,h.analytic _ h.left,h.base,?_⟩
  filter_upwards [(h.open_left.prod h.open_right).eventually_mem
    (show (p,(0 : F)) ∈ U ×ˢ V from ⟨h.left,h.right⟩)] with z hz
  exact sub_eq_zero.symm.trans ((h.iff_graph _ hz.1 _ hz.2).trans eq_comm)

variable {a : ℕ → E → ℂ} {m : ℕ} {s : E → ℂ}

/-- Polynomial coefficients are only required to be holomorphic as germs
at the point in question. No bound uniform in the degree is used. -/
theorem polynomial (hs : AnalyticAt ℂ s p) (hs₀ : s p = 0)
    (ha : ∀ l ∈ Finset.Icc 1 m, AnalyticAt ℂ (a l) p) :
    ∃ u : E → ℂ, AnalyticAt ℂ u p ∧ u p = 0 ∧
      ∀ᶠ z in 𝓝 (p,(0 : ℂ)),
        z.2 + (∑ l ∈ Finset.Icc 1 m, a l z.1 * z.2 ^ (l+1)) = s z.1 ↔ u z.1 = z.2 := by
  let P (z : E × ℂ) := ∑ l ∈ Finset.Icc 1 m, a l z.1 * z.2 ^ l
  have hP : AnalyticAt ℂ P (p,0) :=
    Finset.analyticAt_fun_sum (Finset.Icc 1 m) (f := fun (l : ℕ) (z : E × ℂ) => a l z.1 * z.2 ^ l)
      fun l hl => ((ha l hl).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow l)
  have hz : P (p,0) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    simp only [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hl).1),mul_zero]
  have hv : AnalyticAt ℂ (fun v => P (p,v)) 0 :=
    hP.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hd : HasFDerivAt (fun v => P (p,v) * v) (0 : ℂ →L[ℂ] ℂ) 0 := by
    have d := hv.differentiableAt.hasFDerivAt.mul (hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ))
    simp [hz] at d
    exact d
  have he (z : E × ℂ) : P z * z.2 = ∑ l ∈ Finset.Icc 1 m, a l z.1 * z.2 ^ (l+1) := by
    simp only [P,Finset.sum_mul,pow_succ,mul_assoc]
  obtain ⟨u,hu,h0,ht⟩ :=
    implicit_perturbation hs hs₀ (hP.mul analyticAt_snd) (mul_zero _) hd
  refine ⟨u,hu,h0,?_⟩
  filter_upwards [ht] with z hz
  rw [← he]
  exact hz

end
end KT3.JetInverse

#print axioms KT3.JetInverse.implicit_perturbation
#print axioms KT3.JetInverse.polynomial
