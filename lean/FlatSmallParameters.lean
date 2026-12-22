import FlatParameterPicard
import FlatParameterLocalInverse

/-! # §2.2. Uniqueness and convergence for the whole sequence -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Picard AnalyticGeometry.Picard.Torus
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8500
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Deformation
noncomputable section

open KT3.KahlerOne KT3.LaurentFamily
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {n q : ℕ}

attribute [local instance] picTopology
variable [MeasurableSpace X] [BorelSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hk : g.Kahler)

/-- The neighborhoods are fixed before choosing the sequence. The norm
on Space is the induced norm of the L² space in KahlerOne. -/
theorem small_parameters :
    ∃ B ∈ 𝓝 (0 : Space g), ∃ W ∈ 𝓝 (0 : Pic A), ∃ η : Pic A → Space g,
      η 0 = 0 ∧ ContinuousAt η 0 ∧
      (∀ E ∈ W, η E ∈ B ∧ parameter g hk (η E) = E) ∧
      (∀ a ∈ B, η (parameter g hk a) = a) ∧
      (∀ E : ℕ → Pic A, Tendsto E atTop (𝓝 0) →
        ∀ a : ℕ → Space g, (∀ᶠ k in atTop, a k ∈ B ∧ parameter g hk (a k) = E k) →
          Tendsto (fun k => ‖a k‖) atTop (𝓝 0) ∧
          ∀ᶠ k in atTop, E k ≠ 0 ↔ a k ≠ 0) := by
  obtain ⟨B,hB,W,hW,η,hη,hc,hs,hi⟩ := local_inverse (local_parameter g hk) (parameter_zero g hk)
  refine ⟨B,hB,W,hW,η,hη,hc,hs,hi,?_⟩
  intro E hE a ha
  have hd : (η ∘ E) =ᶠ[atTop] a := by
    filter_upwards [ha] with k hk'
    exact (congrArg η hk'.2.symm).trans (hi (a k) hk'.1)
  have ht := (hc.tendsto.comp hE).congr' hd
  constructor
  · simpa only [hη,norm_zero] using ht.norm
  · filter_upwards [ha,hd] with k hk' he
    apply not_congr
    constructor
    · intro hz
      exact he.symm.trans ((congrArg η hz).trans hη)
    · intro hz
      exact hk'.2.symm.trans ((congrArg (parameter g hk) hz).trans (parameter_zero g hk))

end
end KT3.CI.Deformation
#print axioms KT3.CI.Deformation.small_parameters
