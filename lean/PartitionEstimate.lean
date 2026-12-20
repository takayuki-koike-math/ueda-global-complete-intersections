import Proposition41
import TubeCoordinates

/-! # The estimate from coordinate formulas on a partition -/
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
def PartitionRealization (gauge : H → Cech.Class Y Torus)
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
        ∃ T : ChartTube H (L.b ∘ L.φ),
          Nonempty (CoefficientModel E u (represent ξ) H
            T.toFixed.boundary T.toFixed.bulk T.toFixed.value) ∧
          T.toFixed.value L.v = polar.P.radialIntegral polar.μ radius


omit [FiniteDimensional ℂ H] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem PartitionRealization.toCoordinates
    {gauge : H → Cech.Class Y Torus} {r : HodgeRestriction B H P R V}
    {S : ResidueDuality P R Z K T r.classes} {D : EllipticFamily V E W}
    {represent : Z → E} (h : F.PartitionRealization gauge r S D represent) :
    F.CoordinateRealization gauge r S D represent := by
  intro s b hb k η ht hg L ξ u hu hcl
  obtain ⟨p,hp⟩ := h s b hb k η ht hg L ξ u hu hcl
  refine ⟨p,?_⟩
  filter_upwards [hp] with radius hr
  obtain ⟨T,hT,hv⟩ := hr
  exact ⟨T.toFixed,hT,hv⟩

/-- Neither the differential equations for the two test forms, nor the
Stokes identities, nor a prescribed value of the limiting boundary integral
are premises. The local comparisons still need a geometric realization. -/
theorem uniform_of_partition (conn : ∀ j, IsConnected (U j : Set Y))
    (form : Cech.Class Y ℝ →ₗ[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ x, gauge (form x) = onClass Y turn x)
    (restrict : G →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (gaugeX : B → G) (comm : ∀ ω, restrict (gaugeX ω) = gauge (r.forms ω))
    {O I : Type} [AddCommGroup O] [Module ℂ O] [AddCommGroup I] [Module ℂ I]
    {d : ℕ} (C : Primitive.Charts J (ComplexTangent.H (d+1)))
    (coord : Coordinates C A U F.normal)
    (axis : ∀ j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
      C.w j z = Slice.last d 1 z 0 ∧ (Slice.last d 1 z = 0 → z ∈ C.Y j))
    (localForm : B → J → ComplexTangent.H (d+1) → ComplexTangent.H (d+1) →L[ℂ] ℂ)
    (primitive : ∀ v, r.forms v = 0 → ∃ f, Primitive.Hol C f ∧ Glues C f ∧
      VanishesOnY C f ∧ ∀ j p, p ∈ C.Y j → localForm v j =ᶠ[𝓝 p] fderiv ℂ (f j))
    (identity : ∀ v, (∀ j p, p ∈ C.Y j → localForm v j =ᶠ[𝓝 p] 0) → v = 0)
    (δ : O →ₗ[ℂ] I) (j : I →ₗ[ℂ] P) (hz : ∀ y, δ y = 0)
    (h₁ : Function.Exact δ j) (h₂ : Function.Exact j r.classes)
    (serre : W →ₗ[ℂ] Module.Dual ℂ I) (hserre : serre.Nondegenerate)
    (D : EllipticFamily V E W)
    (represent : Z → E) (hrep : ∀ ξ, (D.C 0).d (represent ξ) = 0)
    (charts : F.PartitionRealization gauge r S D represent) : F.Uniform := by
  exact F.uniform_of_primitives conn form gauge hodge restrict noExt r S gaugeX comm
    C coord axis localForm primitive identity δ j hz h₁ h₂ serre hserre D represent hrep
    (PartitionRealization.toCoordinates F charts)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.PartitionRealization.toCoordinates
#print axioms KT3.LaurentFamily.uniform_of_partition
