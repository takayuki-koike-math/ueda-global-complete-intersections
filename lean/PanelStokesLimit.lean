import PanelStokes
import PanelInnerSerre

/-! # Shrinking the genuine boundary currents -/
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

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


open LaurentFamily.Transverse ResidueCohomology
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
variable [SecondCountableTopology X] (a : PoleForm hi bx by') (u : HolOne bx)
    (α : Test bx)

/-- Values outside the common interval of regular radii never enter the limit. -/
def exteriorValue (s : ℝ) : ℂ :=
  if h : 0 < s ∧ s < P.radius then
    let D := P.outerTube h.1 h.2
    D.D.boundaryCurrent D.C D.K (PoleChart.outer hi gx a u h.1)
  else 0

def interiorValue (s : ℝ) : ℂ :=
  if h : 0 < s ∧ s < P.radius then
    let D := P.innerTube h.1 h.2
    D.D.boundaryCurrent D.C D.K (innerTest gx α a h.1)
  else 0

variable [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (hy : gy.Kahler) (hx : gx.Kahler)
    (ξ : Serre.Group AX (pole i bx) q)
    (Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q)
    (hΞ : CanonicalDual.project (idealLineIso hi bx by') bx q Ξ = ξ)

omit [MeasurableSpace Y] [BorelSpace Y] in
include hy hΞ in
theorem exteriorValue_class :
    Tendsto (P.exteriorValue Ξ.val u) (𝓝[>] (0:ℝ))
      (𝓝 ((SerreTube.factor * sign q) *
        pairing gy (Nat.add_comm 1 q)
          (ImageComparison.onCanonical hi by' q
            (induced (ResidueStalks.Global.residue hi bx by') q ξ))
          (holLinear i (conjugate gx hx u)))) := by
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  apply (P.metric_outer_class u hy hx ξ Ξ hΞ).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)] with t ht hr
  rw [exteriorValue,dite_eq_left (show 0 < t ∧ t < P.radius from ⟨ht,hr⟩)]
  exact (P.outer_boundary Ξ.val u ht hr).symm

theorem interiorValue_limit :
    Tendsto (P.interiorValue a α) (𝓝[>] (0:ℝ))
      (𝓝 (SerreTube.factor *
        ∫ y, P.innerResidue a (P.coeff α) (P.coeff_continuous α) y ∂HodgeVolume.dV gy)) := by
  apply (P.metric_inner α a).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)] with t ht hr
  rw [interiorValue,dite_eq_left (show 0 < t ∧ t < P.radius from ⟨ht,hr⟩)]
  exact (P.inner_boundary a α ht hr).symm

omit [MeasurableSpace Y] [BorelSpace Y] in
include hΞ in
theorem interiorValue_class (v : Anti A) (hv : P.Restricts α v.val) :
    Tendsto (P.interiorValue Ξ.val α) (𝓝[>] (0:ℝ))
      (𝓝 (SerreTube.factor * -(sign q *
        pairing gy (Nat.add_comm 1 q)
          (ImageComparison.onCanonical hi by' q
            (induced (ResidueStalks.Global.residue hi bx by') q ξ))
          (antiClass by' v)))) := by
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have h := P.interiorValue_limit Ξ.val α
  rw [P.innerResidue_class α v hv ξ Ξ hΞ] at h
  exact h

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.exteriorValue_class
#print axioms KT3.SerreRestriction.NormalCover.Panels.interiorValue_limit
#print axioms KT3.SerreRestriction.NormalCover.Panels.interiorValue_class
