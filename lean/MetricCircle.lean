import MeasuredEstimate
import MetricInterior

/-! # Metric tubes in the uniform estimate -/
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
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)
  (G : SerreRestriction.MetricTubes hi gx gy)

open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite


open Transverse SerreRestriction
open ANNS.ChapterIII.ComplexTangent
variable {W : Type} [AddCommGroup W] [Module ℂ W]

def Tested (v : Space gy) (ξ : Serre.Group AX (pole i bx) q)
    (P : Normal.Patch Y (q+1)) : Prop :=
  ∀ y, ∃ R : CenterChart (bx := bx) (i := i) gy P y,
    R.test hi gx (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val
      (antiCycle gy hy (holomorphic gy v))

omit [PreconnectedSpace X] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem Tested.chosenAt {v : Space gy} {ξ : Serre.Group AX (pole i bx) q}
    {P : Normal.Patch Y (q+1)} (h : Tested hi gx gy hy v ξ P) :
    chosen hi gy hy v ξ P := by
  intro y
  obtain ⟨R,hr⟩ := h y
  exact ⟨R.first hi gx _ _ hr⟩

def MetricCircle (gauge : Space gy → Cech.Class Y Torus)
    (D : EllipticFamily (KahlerOne.image gy (KahlerOne.sections i bx by')) E W)
    (represent : Serre.Group AX (pole i bx) q → E) : Prop :=
  ∀ (s : ∀ n, F.Example n) (b : J → ℕ → ℂ),
    (∀ j, LocalRate s j (b j)) →
    ∀ (k : ℕ) (η : ℕ → Space gy), Tendsto η atTop (𝓝 0) →
    (∀ n, gauge (η n) = Cech.classOf F.cover (F.edge (s (n+k)).q) (F.closed _)) →
    ∀ (L : OrthogonalLimit (KahlerOne.image gy (KahlerOne.sections i bx by')) η)
      (ξ : Serre.Group AX (pole i bx) q) (u : ℕ → E),
    Tendsto u atTop (𝓝 (represent ξ)) →
    (∀ᶠ n in atTop, (D.C (L.parameter n)).d (u n) = 0) →
    ∃ (P : Normal.Patch Y (q+1)) (R : Tested hi gx gy hy L.v ξ P)
        (O : Y → Set Y) (hO : ∀ y, O y ∈ 𝓝 y),
      ∀ᶠ radius in 𝓝[>] (0:ℝ),
        ∃ T : ParallelTube (Space gy) (L.b ∘ L.φ),
          Nonempty (CoefficientModel E u (represent ξ) (Space gy)
            T.toRegularized.toChart.toFixed.boundary T.toRegularized.toChart.toFixed.bulk
              T.toRegularized.toChart.toFixed.value) ∧
          ∃ (hp : 0 < radius) (hr : radius < SerreRestriction.bound hi gx by')
            (h : T.F = innerDomain hi gx by' O hO hp hr)
            (V : Angle (i := i) gx by' )
            (J : InnerPanel (innerDomain hi gx by' O hO hp hr)
              (polar hi gx hx gy hy ((G.geometric hi gx gy).tubes hi gx gy hy)
                L.v ξ P (R.chosenAt hi gx gy hy)) (sphere gx by' V radius) radius),
            InnerMatch T.toRegularized.toChart.toFixed L.v
              (J.face T.toRegularized.toChart.toFixed h)

theorem MetricCircle.measured {gauge : Space gy → Cech.Class Y Torus}
    {D : EllipticFamily (KahlerOne.image gy (KahlerOne.sections i bx by')) E W}
    {represent : Serre.Group AX (pole i bx) q → E}
    (C : F.MetricCircle hi gx hx gy hy G gauge D represent) :
    F.MeasuredCircle hi gx hx gy hy (G.geometric hi gx gy) gauge D represent := by
  intro s b hb k η hη he L ξ u hu hd
  obtain ⟨P,R,O,hO,h⟩ := C s b hb k η hη he L ξ u hu hd
  refine ⟨P,R.chosenAt hi gx gy hy,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨T,hT,hp,hr,e,V,J,hj⟩ := hr
  exact ⟨T,hT,J.reads (S := T.toRegularized.toChart.toFixed) e hj⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.Tested.chosenAt
#print axioms KT3.LaurentFamily.MetricCircle
#print axioms KT3.LaurentFamily.MetricCircle.measured
