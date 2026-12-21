import JetMultiInverseBlock

/-! # Finite polynomial inverses in arbitrary codimension

The coefficient of degree d + 2 has one entry for each output coordinate
and multi-index of total degree d + 2. Only the finitely many coefficients
used at this order have to be holomorphic near the given point. -/
open ANNS.ChapterIII ANNS.ChapterIII.Hardy Filter KT3.JetEquations
open scoped Topology Classical
namespace KT3.JetInverse
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}
    {ι : Type} [Fintype ι] {d m : ℕ}

variable {A : ∀ d, E → Entries ι d → ℂ} {s : E → ι → ℂ}

def vectorCorrection (A : ∀ d, E → Entries ι d → ℂ) (m : ℕ)
    (z : E × (ι → ℂ)) : ι → ℂ :=
  ∑ d ∈ Finset.range m, polyBlock (A d) z

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem vectorCorrection_apply (A : ∀ d, E → Entries ι d → ℂ)
    (m : ℕ) (x : E) (v : ι → ℂ) (l : ι) :
    vectorCorrection A m (x,v) l =
      ∑ d ∈ Finset.range m, homogeneous (A d x) l (WithLp.toLp 2 v) := by
  rw [vectorCorrection,Finset.sum_apply]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem vectorCorrection_zero (A : ∀ d, E → Entries ι d → ℂ) (m : ℕ) (x : E) :
    vectorCorrection A m (x,0) = 0 :=
  Finset.sum_eq_zero fun d _ => polyBlock_zero (A d) x

theorem vectorCorrection_regular
    (h : ∀ d < m, ∀ a, AnalyticAt ℂ (fun x => A d x a) p) :
    AnalyticAt ℂ (vectorCorrection A m) (p,0) ∧
      HasFDerivAt (vectorCorrection A m) (0 : E × (ι → ℂ) →L[ℂ] (ι → ℂ)) (p,0) := by
  refine ⟨Finset.analyticAt_fun_sum (Finset.range m) (f := fun d => polyBlock (A d))
    (fun d hd => polyBlock_analytic (h d (Finset.mem_range.mp hd))),?_⟩
  induction m with
  | zero =>
    simpa [vectorCorrection] using (hasFDerivAt_const (𝕜 := ℂ) (0 : ι → ℂ) (p,(0 : ι → ℂ)))
  | succ m ih =>
    have h₁ := ih (fun d hd => h d (Nat.lt_succ_of_lt hd))
    have h₂ := polyBlock_derivative (h m (Nat.lt_succ_self m))
    have he : vectorCorrection A (m+1) = vectorCorrection A m + polyBlock (A m) := by
      funext z
      rw [vectorCorrection,Finset.sum_range_succ]
      rfl
    rw [he]
    simpa only [add_zero] using h₁.add h₂

variable [FiniteDimensional ℂ E]

theorem vector_polynomial (hs : AnalyticAt ℂ s p) (hs₀ : s p = 0)
    (h : ∀ d < m, ∀ a, AnalyticAt ℂ (fun x => A d x a) p) :
    ∃ u : E → ι → ℂ, AnalyticAt ℂ u p ∧ u p = 0 ∧
      HasFDerivAt u (fderiv ℂ s p) p ∧
      (∀ᶠ x in 𝓝 p, u x + vectorCorrection A m (x,u x) = s x) ∧
      (∀ᶠ x in 𝓝 p, u x = 0 ↔ s x = 0) ∧
      (∀ᶠ z in 𝓝 (p,(0 : ι → ℂ)), z.2 + vectorCorrection A m z = s z.1 ↔ u z.1 = z.2) ∧
      ∀ v : E → ι → ℂ, ContinuousAt v p → v p = 0 →
        (∀ᶠ x in 𝓝 p, v x + vectorCorrection A m (x,v x) = s x) → u =ᶠ[𝓝 p] v := by
  obtain ⟨ha,hd⟩ := vectorCorrection_regular h
  have hright : HasFDerivAt (fun v => vectorCorrection A m (p,v))
      (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) 0 := by
    have d := hd.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) p (0 : ι → ℂ))
    simp only [ContinuousLinearMap.zero_comp] at d
    exact d
  obtain ⟨u,hu,hz,he⟩ := implicit_perturbation hs hs₀ ha (vectorCorrection_zero A m p) hright
  have along (v : E → ι → ℂ) (hv : ContinuousAt v p) (hv₀ : v p = 0) :
      ∀ᶠ x in 𝓝 p, v x + vectorCorrection A m (x,v x) = s x ↔ u x = v x := by
    have ht : Tendsto (fun x => (x,v x)) (𝓝 p) (𝓝 (p,(0 : ι → ℂ))) := by
      simpa only [hv₀,id_eq] using tendsto_id.prodMk_nhds hv.tendsto
    exact ht.eventually he
  have eq := (along u hu.continuousAt hz).mono fun _ hx => hx.mpr rfl
  refine ⟨u,hu,hz,?_,eq,?_,he,?_⟩
  · have du := hu.differentiableAt.hasFDerivAt
    have hdu := (hasFDerivAt_id (𝕜 := ℂ) p).prodMk du
    have hdz : HasFDerivAt (vectorCorrection A m)
        (0 : E × (ι → ℂ) →L[ℂ] (ι → ℂ)) (p,u p) := by rw [hz]; exact hd
    have hsum := du.add (hdz.comp p hdu)
    simp only [ContinuousLinearMap.zero_comp,add_zero] at hsum
    have dh : HasFDerivAt s (fderiv ℂ u p) p := hsum.congr_of_eventuallyEq
      (eq.mono fun _ hx => hx.symm)
    rw [dh.fderiv]
    exact du
  · filter_upwards [along (fun _ => 0) continuousAt_const rfl] with x hx
    simpa only [vectorCorrection_zero,add_zero] using hx.symm.trans eq_comm
  · intro v hv hv₀ hv'
    exact ((along v hv hv₀).and hv').mono fun _ hx => hx.1.mp hx.2

end
end KT3.JetInverse

#print axioms KT3.JetInverse.vectorCorrection_apply
#print axioms KT3.JetInverse.vectorCorrection_zero
#print axioms KT3.JetInverse.vectorCorrection_regular
#print axioms KT3.JetInverse.vector_polynomial
