import FaceLocalAtlas

/-! # Pasting changes of variables over corresponding measurable partitions -/

namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 7200


namespace Piece
variable {Z W ι : Type} [MeasurableSpace Z] [MeasurableSpace W] [Countable ι]
    {κ : Z → ι} {τ : W → ι}

theorem measurable {f : ι → Z → W} (hk : ∀ i, MeasurableSet {z | κ z = i})
    (hf : ∀ i, Measurable (f i)) : Measurable (fun z => f (κ z) z) := by
  intro A hA
  rw [show (fun z => f (κ z) z) ⁻¹' A = ⋃ i, {z | κ z = i} ∩ f i ⁻¹' A by
    ext z
    simp]
  exact MeasurableSet.iUnion fun i => (hk i).inter (hf i hA)

private theorem split (μ : Measure Z) (hk : ∀ i, MeasurableSet {z | κ z = i}) :
    μ = Measure.sum fun i => μ.restrict {z | κ z = i} := by
  have hd : Pairwise (fun i j => Disjoint {z | κ z = i} {z | κ z = j}) :=
    fun i j h => disjoint_left.mpr fun z hi hj => h (Eq.trans (Eq.symm hi) hj)
  rw [← Measure.restrict_iUnion hd hk,show (⋃ i, {z | κ z = i}) = univ by ext; simp,
    Measure.restrict_univ]

/-- Source and target agree on the index of the selected piece wherever
the local Jacobian is nonzero. Outside that set no compatibility is needed. -/
theorem change {μ : Measure Z} {ν : Measure W} {f : ι → Z → W} {d : ι → Z → ℝ≥0∞}
    (hk : ∀ i, MeasurableSet {z | κ z = i}) (ht : ∀ i, MeasurableSet {w | τ w = i})
    (hd : ∀ i, Measurable (d i))
    (hf : ∀ i, AEMeasurable (f i) (μ.withDensity (d i)))
    (hm : ∀ i, (μ.withDensity (d i)).map (f i) = ν)
    (hp : ∀ i z, d i z ≠ 0 → τ (f i z) = κ z) :
    let g := fun z => f (κ z) z
    let ρ := fun z => d (κ z) z
    AEMeasurable g (μ.withDensity ρ) ∧ (μ.withDensity ρ).map g = ν := by
  intro g ρ
  let S := fun i => {z | κ z = i}
  let T := fun i => {w | τ w = i}
  have he (i) : (μ.withDensity ρ).restrict (S i) =
      (μ.withDensity (d i)).restrict (S i) := by
    rw [restrict_withDensity (hk i),restrict_withDensity (hk i)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (hk i)] with z hz
    exact congrArg (fun j => d j z) hz
  have hg (i) : g =ᵐ[(μ.withDensity (d i)).restrict (S i)] f i := by
    filter_upwards [ae_restrict_mem (hk i)] with z hz
    exact congrArg (fun j => f j z) hz
  have ha : AEMeasurable g (μ.withDensity ρ) := by
    rw [← Measure.restrict_univ (μ := μ.withDensity ρ),← show (⋃ i, S i) = univ by ext; simp [S],
      aemeasurable_iUnion_iff]
    intro i
    rw [he i]
    exact (hf i).restrict.congr (hg i).symm
  refine ⟨ha,?_⟩
  have ha' := ha
  rw [split (μ.withDensity ρ) hk] at ha'
  rw [split (μ.withDensity ρ) hk,Measure.map_sum ha',split ν ht]
  apply congrArg Measure.sum
  funext i
  change ((μ.withDensity ρ).restrict (S i)).map g = ν.restrict (T i)
  rw [he i,Measure.map_congr (hg i),← hm i,Measure.restrict_map_of_aemeasurable (hf i) (ht i)]
  apply congrArg (Measure.map (f i))
  apply Measure.restrict_congr_set
  apply (ae_withDensity_iff (hd i)).mpr
  filter_upwards with z hz
  exact show κ z = i ↔ τ (f i z) = i by rw [hp i z hz]

end Piece
end
end KT3.SerreTube.Face
#print axioms KT3.SerreTube.Face.Piece.measurable
#print axioms KT3.SerreTube.Face.Piece.change
