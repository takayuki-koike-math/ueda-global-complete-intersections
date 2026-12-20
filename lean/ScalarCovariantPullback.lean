module

public import ANNS.ChapterI.SmoothFormPullback
public import ANNS.ChapterI.ScalarExteriorProduct

/-! # Coordinate change for a scalar connection and its continuous extension

The wedge factors are reversed with the Koszul sign so that the degree
is definitionally p+1. Agreement on the dense regular locus determines
the extension without differentiating a singular primitive at the divisor. -/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace ANNS.FormPullback
open ScalarExteriorProduct

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

def scalarCovariant (α : E → E [⋀^Fin 1]→L[ℝ] ℂ)
    (A : E → E [⋀^Fin p]→L[ℝ] ℂ) (x : E) : E [⋀^Fin (p+1)]→L[ℝ] ℂ :=
  extDeriv A x + (-1 : ℝ)^p • wedge (A x) (α x)

theorem scalarCovariant_change {f : E → F} {x : E}
    {α : E → E [⋀^Fin 1]→L[ℝ] ℂ} {β : F → F [⋀^Fin 1]→L[ℝ] ℂ}
    {A : E → E [⋀^Fin p]→L[ℝ] ℂ} {D : F → F [⋀^Fin p]→L[ℝ] ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hD : DifferentiableAt ℝ D (f x))
    (hα : α x = pullback f β x) (hA : A =ᶠ[𝓝 x] pullback f D) :
    scalarCovariant α A x = pullback f (scalarCovariant β D) x := by
  rw [scalarCovariant,hA.extDeriv_eq,pullback_extDeriv f D hD hf,hA.eq_of_nhds,hα]
  simp only [scalarCovariant,pullback,wedge_pullback]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem extension_change {f : E → F} {x : E} {S : Set E}
    {α : E → E [⋀^Fin 1]→L[ℝ] ℂ} {β : F → F [⋀^Fin 1]→L[ℝ] ℂ}
    {A : E → E [⋀^Fin p]→L[ℝ] ℂ} {D : F → F [⋀^Fin p]→L[ℝ] ℂ}
    {B : E → E [⋀^Fin (p+1)]→L[ℝ] ℂ} {G : F → F [⋀^Fin (p+1)]→L[ℝ] ℂ}
    (hx : x ∈ closure S) (hf : ContDiffAt ℝ ∞ f x)
    (hB : ContinuousAt B x) (hG : ContinuousAt G (f x))
    (h : ∀ᶠ z in 𝓝[S] x, ContDiffAt ℝ ∞ f z ∧ DifferentiableAt ℝ D (f z) ∧
      α z = pullback f β z ∧ (A =ᶠ[𝓝 z] pullback f D) ∧
      scalarCovariant α A z = B z ∧ scalarCovariant β D (f z) = G (f z)) :
    B x = pullback f G x := by
  let : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hc : ContinuousAt (pullback f G) x :=
    ((compContinuousLinearMap_smooth (E := F) (E' := E) (F := ℂ) (p := p+1)).continuous.continuousAt.comp
      (hf.continuousAt_fderiv (by simp))).clm_apply (hG.comp hf.continuousAt)
  refine tendsto_nhds_unique (hB.tendsto.mono_left (nhdsWithin_le_nhds (s := S))) ?_
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [h] with z hz
  obtain ⟨hf',hd,ha,he,hb,hg⟩ := hz
  rw [← hb,scalarCovariant_change hf' hd ha he]
  unfold pullback
  rw [hg]

end ANNS.FormPullback

#print axioms ANNS.FormPullback.scalarCovariant_change
#print axioms ANNS.FormPullback.extension_change
