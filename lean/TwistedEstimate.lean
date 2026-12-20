import NaturalEstimate
import TwistedStep
import BoundaryReading

/-! # Proposition 4.1 with the family of twisted Dolbeault operators -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [CompleteSpace E] [FirstCountableTopology E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)
  {p : pole i bx ⟶ ResidueStalks.image i by'}
  (frames : ResidueStalks.Adapted (ResidueStalks.includePole i bx) p)


open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite

section
variable (res : HolOne bx →ₗ[ℂ] HolOne by')
/-- A section of the actual restriction map onto its image.
Injectivity from Lemma 4.3 identifies it with the unique lift. -/
def formLift : KahlerOne.image gy res →ₗ[ℂ] HolOne bx :=
  ((restrictForms gy res).rangeRestrict.exists_rightInverse_of_surjective
    (restrictForms gy res).range_rangeRestrict).choose

omit [SecondCountableTopology X] [CompactSpace X] [PreconnectedSpace X]
    [T2Space X] [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem formLift_eq (a : KahlerOne.image gy res) :
    restrictForms gy res (formLift gy res a) = a.val := by
  have h := ((restrictForms gy res).rangeRestrict.exists_rightInverse_of_surjective
    (restrictForms gy res).range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun h a)

end

variable (hl : ExteriorLifts hi gx hx gy hy frames)
variable {n r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X]
    (C₀ : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P₀ : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C₀.chart j).source))




variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {D : DolbeaultComplex E C₀.compatible Z}
    (R : DolbeaultRead D (idealLine hi bx by') (q+1+1) q)

abbrev poleParameter :=
  AntiParameter.ofKahler (idealLine hi bx by') gx hx (formLift gy (KahlerOne.sections i bx by'))

variable (h₁ : ∀ a y, ∃ x, ∀ u, D.mid.pair
      ((poleParameter hi gx hx gy).prevAction R a u) y = D.prev.pair u x)
    (h₂ : ∀ a y, ∃ x, ∀ u, D.next.pair
      ((poleParameter hi gx hx gy).midAction R a u) y = D.mid.pair u x)
    (K₀ : TwistedFrames C₀ ((poleParameter hi gx hx gy).twist R h₁ h₂))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C₀.PositiveChartDensity)
    (hg : C₀.SmoothHermitian g) (hρ : C₀.SmoothDensity ρ)
    (pair : ∀ u v, C₀.sobolevMetricInner P₀ g ρ u v = D.mid.pair u v)
    (prev : ∀ u, Continuous (D.prev.pair u))

theorem uniform_of_twisted_frames
    (conn : ∀ j, IsConnected (U j : Set Y))
    (noExt : ∀ m : ℕ, 0 < m → ∀ u,
      pullUnit i u ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' (KahlerOne.sections i bx by') C)
    (charts :
      let b := (poleParameter hi gx hx gy).twist R h₁ h₂
      let L := K₀.serreFamily C₀ P₀ (idealLineIso hi bx by') bx R b g ρ hg hρ pair prev
      let r₀ := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
      F.CircleRealization (HodgeGauge.gauge (realEquiv gy hy) r₀) r₀
        (sequenceDuality hi gx hx gy hy frames hl) L
        (fun ξ => (R.atZero C₀ b).prev.symm
          (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val)) :
    F.Uniform := by
  let b := (poleParameter hi gx hx gy).twist R h₁ h₂
  let L := K₀.serreFamily C₀ P₀ (idealLineIso hi bx by') bx R b g ρ hg hρ pair prev
  exact F.uniform_of_naturality hi gx hx gy hy frames hl conn noExt a
    L (R.atZero C₀ b) (CircleRealization.toParallel F charts)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.formLift_eq
#print axioms KT3.LaurentFamily.poleParameter
#print axioms KT3.LaurentFamily.uniform_of_twisted_frames
