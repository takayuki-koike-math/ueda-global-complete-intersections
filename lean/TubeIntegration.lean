import FixedTube
import ResidueIntegral
import Step2Limit
import PowerReduction

/-!
# Stokes and residue comparison on shrinking tubes

At each radius use the same limiting direction from (4.14). The test forms
and the geometric currents may vary with the radius. It suffices that each
of these gives zero; there is no Stokes argument on a second annulus.
-/
namespace KT3
open Filter MeasureTheory Topology
open scoped Topology
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Submodule ℂ H} {η : ℕ → H} (L : OrthogonalLimit V η)

/-- Data before taking either limit. The coordinate identity compares the
ANNS boundary current with the angular pullback at positive radius. -/
structure PolarModel (pair : ℂ) where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [haus : T2Space X]
  [countable : FirstCountableTopology X]
  [measurable : MeasurableSpace X]
  [opens : OpensMeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  dim : ℕ
  P : Normal.Patch X dim
  representative : (∫ x, P.theta x ∂μ) = pair

attribute [instance] PolarModel.top PolarModel.haus PolarModel.compact PolarModel.countable
  PolarModel.measurable PolarModel.opens PolarModel.finite

variable {pair : ℂ}

def PolarModel.Realizes (P : PolarModel pair) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S : FixedTube H (L.b ∘ L.φ),
    Nonempty (Step2Data H S.boundary S.bulk S.value) ∧
    S.value L.v = P.P.radialIntegral P.μ r

variable [FiniteDimensional ℂ H]

theorem fixed_zero (S : FixedTube H (L.b ∘ L.φ))
    (D : Step2Data H S.boundary S.bulk S.value) : S.value L.v = 0 :=
  (S.eval_eq D.limits L.v).symm.trans (L.boundary_zero (S.toTubeStokes D.limits))

theorem zero_at_small_radii (P : PolarModel pair) (h : P.Realizes L) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P.P.radialIntegral P.μ r = 0 := by
  filter_upwards [h] with r hr
  obtain ⟨S,⟨D⟩,eq⟩ := hr
  exact eq.symm.trans (fixed_zero L S D)

theorem pair_zero (P : PolarModel pair) (h : P.Realizes L) : pair = 0 := by
  have hr := P.P.residue_limit P.μ
  rw [P.representative] at hr
  have he : -(2 * (Real.pi : ℂ) * Complex.I) * pair = 0 :=
    tendsto_nhds_unique (hr.congr' (zero_at_small_radii L P h)) tendsto_const_nhds
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero))

/-- Bridge to the previous reduction without assuming that the radial
integrals are independent of radius or what their limit should be. -/
theorem tube_data (P : PolarModel pair) (h : P.Realizes L) :
    Nonempty (TubeData (H →L[ℝ] ℂ) (H →L[ℝ] ℂ) L pair) := by
  obtain ⟨_,S,⟨D⟩,_⟩ := h.exists
  refine ⟨S.toTubeStokes D.limits,P.P.radialIntegral P.μ,0,rfl,?_,?_⟩
  · rw [L.boundary_zero]
    exact zero_at_small_radii L P h
  · simpa only [sub_zero,P.representative] using P.P.residue_limit P.μ

end
end KT3

#print axioms KT3.fixed_zero
#print axioms KT3.zero_at_small_radii
#print axioms KT3.pair_zero
#print axioms KT3.tube_data
