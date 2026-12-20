import TwistPoleInclusion
import MeasuredCharts
import TransverseSerre

/-! # The measured chart comparison for the actual residue complex

The pointwise data specify chart maps, their derivatives and the
transversal contraction on the boundary. The action of the inclusion,
frame normalization and gluing are proved by the preceding modules.
-/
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
open LaurentFamily (residueComplex)

/-- A single local reading uses the derivative of the actual coordinate
change on the common open set. -/
structure MeasuredRead (C : Charts gx gy Ω P t) (j : C.F.C.Index) (z : C.F.E) where
  F : ReadingFrames hi bx by' ((C.F.C.chart j).symm z)
  target : z ∈ (C.F.C.chart j).target
  L : C.F.E ≃L[ℝ] H F.c.val.dim
  smooth : ContDiffOn ℝ ∞ F.coord F.domain
  linear : fderiv ℝ F.coord z = L.toContinuousLinearMap

namespace MeasuredRead
variable {hi gx gy} {C : Charts gx gy Ω P t} {j : C.F.C.Index} {z : C.F.E}
    (R : MeasuredRead hi gx gy C j z)

def read : PolarRead hi gx gy (residueComplex hi bx by') C j z :=
  R.F.toRead R.L R.target R.smooth R.linear (R.F.inclusion R.L)

omit [T2Space Y] in
theorem normalized : R.read.Normalized := R.F.normalized

end MeasuredRead

def MeasuredReadings : Prop :=
  ∃ (ρ : X → ℝ) (P : Normal.Patch Y (q+1)), Continuous ρ ∧
    (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧ (∀ y, ρ (i.val.base y) = 0) ∧
    (∀ x, Nonempty (Center (V := line A) v.val θ.val gy P x (H (q+1)) (H (q+1+1)))) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ M : Measured gx gy (outside ρ t) P t,
      (∀ x ∈ outside ρ t, ∃ R : MeasuredRead hi gx gy M.charts (M.a x) (M.z x),
        (M.F.C.chart (M.a x)).symm (M.z x) = x ∧ M.v x = (R.F.display R.L).normalized gx) ∧
      (∀ x l, (M.F.C.chart (M.j x l)).symm (M.y x l) ∈ outside ρ t ∧
        ∃ R : MeasuredRead hi gx gy M.charts (M.j x l) (M.y x l), R.read.OnFace u a)

variable {hi gx gy u v a θ}

omit [T2Space Y] in
theorem MeasuredReadings.toMeasuredCharts (H : MeasuredReadings hi gx gy u v a θ) :
    MeasuredCharts hi gx gy (residueComplex hi bx by') u v a θ := by
  obtain ⟨ρ,P,hc,hp,hz,hr,he⟩ := H
  refine ⟨ρ,P,hc,hp,hz,hr,?_⟩
  filter_upwards [he] with t ht
  obtain ⟨M,hm,hf⟩ := ht
  refine ⟨M,?_,?_⟩
  · intro x hx
    obtain ⟨R,hx',hv⟩ := hm x hx
    exact ⟨R.read,R.normalized,hx',hv⟩
  · intro x l
    obtain ⟨hx,R,h⟩ := hf x l
    exact ⟨hx,R.read,R.normalized,h⟩

omit [T2Space Y] in
theorem MeasuredReadings.toNormalizedCharts (H : MeasuredReadings hi gx gy u v a θ) :
    NormalizedCharts hi gx gy (residueComplex hi bx by') u v a θ :=
  H.toMeasuredCharts.toNormalizedCharts

open LaurentFamily.Transverse

theorem measured_tubes {hy : gy.Kahler}
    (H : ∀ (s : PoleForm hi bx by') (θ : dualCycle by'), trace hi s = θ.val →
      (∃ w : dualCycle bx, (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
        derivative hi bx by' s) →
      ∀ u, MeasuredReadings hi gx gy u (antiCycle gy hy ((KahlerOne.sections i bx by') u)) s θ) :
    Tubes hi gx gy hy :=
  fun s θ hs hw u => (H s θ hs hw u).toNormalizedCharts

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.MeasuredRead.normalized
#print axioms KT3.SerreRestriction.MeasuredReadings.toMeasuredCharts
#print axioms KT3.SerreRestriction.MeasuredReadings.toNormalizedCharts
#print axioms KT3.SerreRestriction.measured_tubes
