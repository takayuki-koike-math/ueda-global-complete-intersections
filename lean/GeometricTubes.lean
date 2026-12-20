import CentralFiber

/-! # Intrinsic tube comparison from the first-order local readings -/

namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


open ANNS.ChapterIII.ComplexTangent
open LaurentFamily LaurentFamily.Transverse

def GeometricReadings : Prop :=
  ∃ (ρ : X → ℝ) (P : Normal.Patch Y (q+1)), Continuous ρ ∧
    (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧ (∀ y, ρ (i.val.base y) = 0) ∧
    (∀ x, Nonempty (Transverse.Fiber hi gy u a P x (H (q+1)) (H (q+1+1)))) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ M : Measured gx gy (outside ρ t) P t,
      (∀ x ∈ outside ρ t, ∃ R : MeasuredRead hi gx gy M.charts (M.a x) (M.z x),
        (M.F.C.chart (M.a x)).symm (M.z x) = x ∧ M.v x = (R.F.display R.L).normalized gx) ∧
      (∀ x l, (M.F.C.chart (M.j x l)).symm (M.y x l) ∈ outside ρ t ∧
        ∃ R : MeasuredRead hi gx gy M.charts (M.j x l) (M.y x l), R.read.OnFace u a)


def GeometricTubes : Prop :=
  ∀ (a : PoleForm hi bx by'),
    (∃ w : dualCycle bx, (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
      derivative hi bx by' a) →
    ∀ u, GeometricReadings hi gx gy u a

theorem GeometricTubes.tubes (hy : gy.Kahler) (G : GeometricTubes hi gx gy) :
    Tubes hi gx gy hy := by
  apply measured_tubes
  intro s θ hs hw u
  obtain ⟨ρ,P,hρ,hp,hz,h,he⟩ := G s hw u
  exact ⟨ρ,P,hρ,hp,hz,fun x => ⟨Transverse.Fiber.center hi gy hy u s hs
    (Classical.choice (h x))⟩,he⟩

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.GeometricTubes.tubes
