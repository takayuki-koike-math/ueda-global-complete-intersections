import ParallelRealization
import PolarBoundary
import PaperOrder

/-! # The normalized residue and the coordinate form of the last boundary integral -/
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
set_option maxHeartbeats 810000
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



open ANNS ANNS.ManifoldSimplexCurrents ANNS.EmbeddedBoundary ANNS.ChartOpenForms ANNS.ManifoldExteriorDerivative ANNS.ManifoldFormMaps
open ANNS.ScalarExteriorProduct Step2Flat
open StructureDual HolBundle HolBundle.Presentation

variable {v : H} {b : ℕ → H} {z : ℂ}

/-- A parametrization of the boundary current on arbitrary test forms
and two pointwise formulas for the simple pole and its numerator. -/
def OnCircle (S : FixedTube H b) (v : H) (P : PolarModel z) (t : ℝ) : Prop :=
  ∃ (B : BoundaryCharts S P.P P.μ t) (p : ℕ) (h : p+1 = S.F.n)
      (γ : P.X → ℝ → KT3.Step2Flat.Form S.F.E p),
    (∀ x l, coordinate (S.F.C.chart (B.j x l)) (scalarForm S.F.C S.ξ.val) (B.y x l) =
      Normal.reindex h ((P.P.w x (t • Normal.dir l))⁻¹ • left (B.T x l).dw (γ x l))) ∧
    (∀ x l, Normal.reindex (h.trans B.e) (B.c x l •
      left (coordinate (S.F.C.chart (B.j x l)) (S.α v) (B.y x l)) (γ x l)) = (B.T x l).u)

omit [FiniteDimensional ℂ H] in
theorem OnCircle.integral {S : FixedTube H b} {P : PolarModel z} {t : ℝ}
    (e : OnCircle S v P t) : S.value v = P.P.radialIntegral P.μ t := by
  obtain ⟨B,p,h,γ,hp,hn⟩ := e
  exact B.value v h γ hp hn

/-- On a compact base the central density is checked before integration. -/
def centerModel [FirstCountableTopology Y] {q : ℕ} {by' : A.Pure (q+1)}
    (g : Fundamental.Metric by') (u : Anti A)
    (θ : CanonicalDual.Cocycles (line A) (q+1) q)
    (P : Normal.Patch Y (q+1))
    (h : P.theta = Hodge.value g ((Partners.evaluation (line A).data).flip.wedge u.val θ.val)) :
    PolarModel (testFirst g u θ) := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  refine { X := Y, μ := HodgeVolume.dV g, dim := q+1, P := P, representative := ?_ }
  rw [h]
  rfl
/-- The charts are for these sections, after scaling, rotation, deleting
a finite prefix and following the direction subsequence. -/
def CircleRealization (gauge : H → Cech.Class Y Torus)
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
          OnCircle T.toRegularized.toChart.toFixed L.v polar radius


omit [FiniteDimensional ℂ H] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem CircleRealization.toParallel
    {gauge : H → Cech.Class Y Torus} {r : HodgeRestriction B H P R V}
    {S : ResidueDuality P R Z K T r.classes} {D : EllipticFamily V E W}
    {represent : Z → E} (h : F.CircleRealization gauge r S D represent) :
    F.ParallelRealization gauge r S D represent := by
  intro s b hb k η ht hg L ξ u hu hcl
  obtain ⟨p,hp⟩ := h s b hb k η ht hg L ξ u hu hcl
  refine ⟨p,?_⟩
  filter_upwards [hp] with radius hr
  obtain ⟨T,hT,hv⟩ := hr
  exact ⟨T,hT,hv.integral⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.OnCircle.integral
#print axioms KT3.LaurentFamily.centerModel
#print axioms KT3.LaurentFamily.CircleRealization.toParallel
