import PartitionEstimate
import HodgeGauge
import RegularizedTube

/-! # The estimate from the regularized local expressions -/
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
def RegularizedRealization (gauge : H → Cech.Class Y Torus)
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
        ∃ T : RegularizedTube H (L.b ∘ L.φ),
          Nonempty (CoefficientModel E u (represent ξ) H
            T.toChart.toFixed.boundary T.toChart.toFixed.bulk T.toChart.toFixed.value) ∧
          T.toChart.toFixed.value L.v = polar.P.radialIntegral polar.μ radius


omit [FiniteDimensional ℂ H] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem RegularizedRealization.toCoordinates
    {gauge : H → Cech.Class Y Torus} {r : HodgeRestriction B H P R V}
    {S : ResidueDuality P R Z K T r.classes} {D : EllipticFamily V E W}
    {represent : Z → E} (h : F.RegularizedRealization gauge r S D represent) :
    F.CoordinateRealization gauge r S D represent := by
  intro s b hb k η ht hg L ξ u hu hcl
  obtain ⟨p,hp⟩ := h s b hb k η ht hg L ξ u hu hcl
  refine ⟨p,?_⟩
  filter_upwards [hp] with radius hr
  obtain ⟨T,hT,hv⟩ := hr
  exact ⟨T.toChart.toFixed,hT,hv⟩



/-- The gauge and its compatibility with pulled-back forms are the ones
constructed from the real inclusion and the Hodge square. -/
theorem uniform_of_regular {X : TopCat.{0}}
    (conn : ∀ j, IsConnected (U j : Set Y))
    (eX : Cech.Class X ℝ ≃ₗ[ℝ] P) (eY : Cech.Class Y ℝ ≃ₗ[ℝ] R)
    (restrict : Cech.Class X Torus →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (restrictR : Cech.Class X ℝ → Cech.Class Y ℝ)
    (natural : ∀ x, r.classes (eX x) = eY (restrictR x))
    (hturn : ∀ x, restrict (onClass X turn x) = onClass Y turn (restrictR x))
    (D : EllipticFamily V E W) (hw : Subsingleton W)
    (represent : Z → E) (hrep : ∀ ξ, (D.C 0).d (represent ξ) = 0)
    (charts : F.RegularizedRealization (HodgeGauge.gauge eY r) r S D represent) : F.Uniform := by
  exact F.uniform_of_charts conn (HodgeGauge.form eY r) _ (HodgeGauge.hodge eY r)
    restrict noExt r S (HodgeGauge.gaugeX eX r)
    (HodgeGauge.comm eX eY r restrictR natural restrict hturn) D hw represent hrep
    (RegularizedRealization.toCoordinates F charts)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.RegularizedRealization.toCoordinates
#print axioms KT3.LaurentFamily.uniform_of_regular
