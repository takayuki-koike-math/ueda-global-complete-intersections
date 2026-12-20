import RegularEstimate
import ParallelPatch

/-! # Realization in the frames constructed by parallel transport -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



namespace KT3.LaurentFamily
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open KT3.Primitive
noncomputable section

variable {H E W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [AddCommGroup W] [Module ℂ W]
  {V : Submodule ℂ H} {η : ℕ → H}

variable {Y : TopCat.{0}} [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : ComplexGeometry.Atlas Y}
  (F : LaurentFamily A U Q)
  {G : Type} [AddCommGroup G]
  {B P R Z K T : Type} [AddCommGroup B] [Module ℂ B]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup T] [Module ℂ T]


/-- The charts are for these sections, after scaling, rotation, deleting
a finite prefix and following the direction subsequence. -/
def ParallelRealization (gauge : H → Cech.Class Y Torus)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (D : EllipticFamily V E W) (represent : Z → E) : Prop :=
  ∀ (s : ∀ n, F.Example n) (b : J → ℕ → ℂ),
    (∀ j, LocalRate s j (b j)) →
    ∀ (k : ℕ) (η : ℕ → H), Tendsto η atTop (𝓝 0) →
    (∀ n, gauge (η n) = Cech.classOf F.cover (F.edge (s (n+k)).q) (F.closed _)) →
    ∀ (L : OrthogonalLimit V η) (ξ : Z) (u : ℕ → E),
    Tendsto u atTop (𝓝 (represent ξ)) →
    (∀ᶠ n in atTop, (D.C (L.parameter n)).d (u n) = 0) →
    ∃ polar : PolarModel (S.serreY (S.residue ξ) (r.hodgeY L.v)),
      ∀ᶠ radius in 𝓝[>] (0:ℝ),
        ∃ T : ParallelTube H (L.b ∘ L.φ),
          Nonempty (CoefficientModel E u (represent ξ) H
            T.toRegularized.toChart.toFixed.boundary T.toRegularized.toChart.toFixed.bulk T.toRegularized.toChart.toFixed.value) ∧
          T.toRegularized.toChart.toFixed.value L.v = polar.P.radialIntegral polar.μ radius


omit [FiniteDimensional ℂ H] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem ParallelRealization.toRegularized
    {gauge : H → Cech.Class Y Torus} {r : HodgeRestriction B H P R V}
    {S : ResidueDuality P R Z K T r.classes} {D : EllipticFamily V E W}
    {represent : Z → E} (h : F.ParallelRealization gauge r S D represent) :
    F.RegularizedRealization gauge r S D represent := by
  intro s b hb k η ht hg L ξ u hu hcl
  obtain ⟨p,hp⟩ := h s b hb k η ht hg L ξ u hu hcl
  refine ⟨p,?_⟩
  filter_upwards [hp] with radius hr
  obtain ⟨T,hT,hv⟩ := hr
  exact ⟨T.toRegularized,hT,hv⟩

end
end KT3.LaurentFamily

#print axioms KT3.LaurentFamily.ParallelRealization.toRegularized
