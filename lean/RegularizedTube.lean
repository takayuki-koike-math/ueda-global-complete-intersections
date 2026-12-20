import PartitionExtension
/-! # The regularized local expression suffices off the hypersurface. -/
namespace KT3
open Filter Topology TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
open Step2Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


theorem RegularizedPatch.agree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {α : E → Form E 1} (P : RegularizedPatch α p)
    {B : E → Form E (p+1)} (hc : ContinuousOn B P.U) (he : EqOn B P.B P.V) :
    EqOn B P.B P.U := by
  intro y hy
  have : NeBot (𝓝[P.V] y) := mem_closure_iff_nhdsWithin_neBot.mp (P.dense hy)
  exact tendsto_nhds_unique ((hc y hy).mono_left (nhdsWithin_mono _ P.sub))
    (((P.smooth_B.continuousOn y hy).mono_left (nhdsWithin_mono _ P.sub)).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ hx => (he hx).symm))

structure RegularizedTube (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (b : ℕ → H) where
  F : TubeAmbient
  a : ℕ → TubeTest F.C F.K F.n
  s : ℕ → TubeTest F.C F.K (F.n+1)
  ξ : TubeTest F.C F.K F.n
  α : H →ₗ[ℝ] Section (E := F.E) (M := F.M) 1
  smooth : ∀ v j, ContDiffOn ℝ ∞ (coordinate (F.C.chart j) (α v)) (F.C.chart j).target
  collar : ∀ᶠ i in atTop, ∀ x ∈ F.D.boundary, ∃ (j : F.C.Index) (y : F.E),
    y ∈ (F.C.chart j).target ∧ (F.C.chart j).symm y = x ∧
    ∃ P : RegularizedPatch (coordinate (F.C.chart j) (α (b i))) F.n,
      P.U ⊆ (F.C.chart j).target ∧ EqOn (coordinate (F.C.chart j) (scalarForm F.C (s i).val)) P.B P.V ∧
      y ∈ P.V ∧ coordinate (F.C.chart j) (scalarForm F.C (a i).val) =ᶠ[𝓝 y] P.toPartition.total
  interior : ∀ᶠ i in atTop, ∀ x ∈ F.Ω, ∃ (j : F.C.Index) (y : F.E),
    y ∈ (F.C.chart j).target ∧ (F.C.chart j).symm y = x ∧
    ∃ P : RegularizedPatch (coordinate (F.C.chart j) (α (b i))) F.n,
      P.U ⊆ (F.C.chart j).target ∧ EqOn (coordinate (F.C.chart j) (scalarForm F.C (s i).val)) P.B P.V ∧ y ∈ P.U

def RegularizedTube.toChart {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b : ℕ → H} (T : RegularizedTube H b) : ChartTube H b where
  F := T.F
  a := T.a
  s := T.s
  ξ := T.ξ
  α := T.α
  smooth := T.smooth
  collar := by
    filter_upwards [T.collar] with i h
    intro x hx
    obtain ⟨j,y,hy,he,P,hs,hg,hv,ha⟩ := h x hx
    have hc := ManifoldExteriorDerivative.coordinate_smooth T.F.C (T.s i).val j
    exact ⟨j,y,hy,he,P.toPartitionOf (P.agree (hc.continuousOn.mono hs) hg),hv,ha⟩
  interior := by
    filter_upwards [T.interior] with i h
    intro x hx
    obtain ⟨j,y,hy,he,P,hs,hg,hu⟩ := h x hx
    have hc := ManifoldExteriorDerivative.coordinate_smooth T.F.C (T.s i).val j
    exact ⟨j,y,hy,he,P.toPartitionOf (P.agree (hc.continuousOn.mono hs) hg),hu⟩

end
end KT3
#print axioms KT3.RegularizedPatch.agree
#print axioms KT3.RegularizedTube.toChart
