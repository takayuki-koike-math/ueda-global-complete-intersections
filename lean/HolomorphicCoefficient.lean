import LocalCoefficient

/-!
# Holomorphic multipliers and the numerator of a simple pole

The chart itself is only a smooth real map. The function represented in
its complex coordinates is holomorphic away from the divisor.
-/
namespace KT3.Step2Flat
open ContinuousAlternatingMap (ofSubsingletonLIE)
open Filter Topology
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p n : ℕ} {x : E}

def chartOne (D : E →L[ℝ] (Fin n → ℂ)) (i : Fin n) : Form E 1 :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
    ((ContinuousLinearMap.proj i).comp D)

/-- The real chart derivative sends a complex linear functional on the
coordinate polydisc to a complex combination of the coordinate differentials. -/
theorem chart_differential (D : E →L[ℝ] (Fin n → ℂ)) (L : (Fin n → ℂ) →L[ℂ] ℂ) :
    ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
      ((L.restrictScalars ℝ).comp D) =
    ∑ i : Fin n, L (Pi.single i 1) • chartOne D i := by
  ext v
  rw [ContinuousAlternatingMap.sum_apply]
  have he (y : Fin n → ℂ) : y = ∑ i : Fin n, y i • Pi.single i (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change L (D (v 0)) = ∑ i : Fin n, L (Pi.single i 1) * (D (v 0) i)
  conv => lhs; rw [he (D (v 0)), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem dc_mem_chart {q : E → ℂ} {z : E → Fin n → ℂ} {Q : (Fin n → ℂ) → ℂ}
    (hz : DifferentiableAt ℝ z x) (hQ : DifferentiableAt ℂ Q (z x))
    (he : q =ᶠ[𝓝 x] Q ∘ z) :
    dc q x ∈ Submodule.span ℂ {a | a ∈ List.ofFn (chartOne (fderiv ℝ z x))} := by
  have h := (hQ.hasFDerivAt.restrictScalars ℝ).comp x hz.hasFDerivAt
  rw [dc, he.fderiv_eq, h.fderiv, chart_differential]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- This is the local identity dq ∧ Ξ = 0 with the holomorphic top degree
expressed by a wedge of all the coordinate differentials. -/
theorem holomorphic_top_zero [FiniteDimensional ℝ E]
    {q : E → ℂ} {z : E → Fin n → ℂ} {Q : (Fin n → ℂ) → ℂ}
    (hz : DifferentiableAt ℝ z x) (hQ : DifferentiableAt ℂ Q (z x))
    (he : q =ᶠ[𝓝 x] Q ∘ z) (γ : Form E p) :
    left (dc q x) (topWedge (List.ofFn (chartOne (fderiv ℝ z x))) γ) = 0 :=
  (topWedge_degree _ γ).annihilates (dc_mem_chart hz hQ he)

variable [FiniteDimensional ℝ E]

theorem smooth_dc {U : Set E} {w : E → ℂ} (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (dc w) U :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).toContinuousLinearMap.contDiff
    |>.comp_contDiffOn (hw.fderiv_of_isOpen ho (by simp))

theorem simple_pole_numerator {U V : Set E} {w : E → ℂ} {γ : E → Form E p}
    {Ξ : E → Form E (p+1)} (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hg : ContDiffOn ℝ ∞ γ U) (hne : ∀ y ∈ V, w y ≠ 0)
    (he : ∀ y ∈ V, Ξ y = (w y)⁻¹ • left (dc w y) (γ y)) :
    ContDiffOn ℝ ∞ (fun y => left (dc w y) (γ y)) U ∧
      ∀ y ∈ V, w y • Ξ y = left (dc w y) (γ y) := by
  refine ⟨left_smooth (smooth_dc ho hw) hg, ?_⟩
  intro y hy
  rw [he y hy]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hne y hy)]

end
end KT3.Step2Flat

#print axioms KT3.Step2Flat.chart_differential
#print axioms KT3.Step2Flat.dc_mem_chart
#print axioms KT3.Step2Flat.holomorphic_top_zero
#print axioms KT3.Step2Flat.simple_pole_numerator
