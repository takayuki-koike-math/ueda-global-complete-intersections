import JetMultiExpansionUnique
import JetMultiInverse

/-! # Normal expansion in the maximum norm, using the finite inverse polynomials -/
open Filter Set Metric Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Hardy Oka.Preparation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace KT3.NormalExpansion
noncomputable section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × W ι → ℂ} {x : E} {r : ℝ} {K : Set E}
    {P : FormalMultilinearSeries ℂ (W ι) ℂ}

open JetEquations JetInverse
variable {g : E × (ι → ℂ) → (ι → ℂ)}

abbrev coordinates (ι : Type) [Fintype ι] : W ι ≃L[ℂ] (ι → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)

def inCoordinates (g : E × (ι → ℂ) → (ι → ℂ)) (p : E × W ι) : ι → ℂ :=
  g (p.1,coordinates ι p.2)

def vectorTerms (g : E × (ι → ℂ) → (ι → ℂ)) (d : ℕ) (y : E) : Entries ι d → ℂ :=
  terms (inCoordinates g) y d

theorem inCoordinates_analytic (hg : AnalyticAt ℂ g (x,0)) (l : ι) :
    AnalyticAt ℂ (fun p => inCoordinates g p l) (x,0) := by
  have h : AnalyticAt ℂ (fun p => g p l) (x,0) :=
    (analyticAt_pi_iff (f := fun i p => g p i)).mp hg l
  exact h.comp_of_eq (f := fun p : E × W ι => (p.1,coordinates ι p.2))
    (analyticAt_fst.prod (((coordinates ι).analyticAt _).comp (f := Prod.snd) analyticAt_snd))
    (by rw [map_zero])

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem inCoordinates_zero (hg : g (x,0) = 0)
    (hd : HasFDerivAt (fun z => g (x,z)) (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) 0) (l : ι) :
    inCoordinates g (x,0) l = 0 ∧ fderiv ℂ (fun z => inCoordinates g (x,z) l) 0 = 0 := by
  refine ⟨by simp [inCoordinates,hg],?_⟩
  have h₁ : HasFDerivAt (fun z => g (x,z)) (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) (coordinates ι 0) := by
    rw [map_zero]
    exact hd
  have h₂ : HasFDerivAt (fun z => g (x,coordinates ι z)) (0 : W ι →L[ℂ] (ι → ℂ)) 0 := by
    simpa only [ContinuousLinearMap.zero_comp] using!
      h₁.comp 0 ((coordinates ι).toContinuousLinearMap.hasFDerivAt)
  have h₃ : HasFDerivAt (fun z => inCoordinates g (x,z) l) (0 : W ι →L[ℂ] ℂ) 0 := by
    simpa only [ContinuousLinearMap.comp_zero] using!
      ((ContinuousLinearMap.proj l : (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp 0 h₂)
  exact h₃.fderiv

variable [FiniteDimensional ℂ E]

theorem vectorTerms_analytic [Nonempty ι] (hg : AnalyticAt ℂ g (x,0)) (d : ℕ) (a : Entries ι d) :
    AnalyticAt ℂ (fun y => vectorTerms g d y a) x :=
  terms_analytic (inCoordinates_analytic hg) d a

theorem vector_expansion (hg : AnalyticAt ℂ g (x,0))
    (hz : ∀ᶠ y in 𝓝 x, g (y,0) = 0 ∧
      HasFDerivAt (fun z => g (y,z)) (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) 0) (m : ℕ) :
    (fun p => g p - vectorCorrection (vectorTerms g) m p)
      =O[𝓝 (x,0)] (fun p => ‖p.2‖ ^ (m+2)) := by
  let L := (coordinates ι).symm.toContinuousLinearMap
  have ht : Tendsto (fun p : E × (ι → ℂ) => (p.1,L p.2)) (𝓝 (x,0)) (𝓝 (x,0)) := by
    have h : Continuous (fun p : E × (ι → ℂ) => (p.1,L p.2)) := by fun_prop
    simpa only [map_zero] using h.tendsto (x,0)
  have hs : (fun p : E × (ι → ℂ) => ‖L p.2‖)
      =O[𝓝 (x,0)] (fun p => ‖p.2‖) := by
    refine IsBigO.of_bound ‖L‖ ?_
    filter_upwards with p
    simpa only [norm_norm] using L.le_opNorm p.2
  have ha (l : ι) : (fun p => (g p - vectorCorrection (vectorTerms g) m p) l)
      =O[𝓝 (x,0)] (fun p => ‖p.2‖ ^ (m+2)) := by
    have h := expansion_zero (inCoordinates_analytic hg)
      (hz.mono fun _ h => inCoordinates_zero h.1 h.2) m l
    refine ((h.comp_tendsto ht).trans (hs.pow (m+2))).congr' ?_ EventuallyEq.rfl
    filter_upwards with p
    rw [Pi.sub_apply,vectorCorrection_apply]
    rfl
  exact isBigO_pi.mpr ha

end
end KT3.NormalExpansion
#print axioms KT3.NormalExpansion.inCoordinates_analytic
#print axioms KT3.NormalExpansion.inCoordinates_zero
#print axioms KT3.NormalExpansion.vectorTerms_analytic
#print axioms KT3.NormalExpansion.vector_expansion
