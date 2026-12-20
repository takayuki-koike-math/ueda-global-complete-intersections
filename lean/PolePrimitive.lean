import RegularizedGluing
import PoleBranches

/-! # Agreement of Laurent primitives in the scalar gauge -/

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
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    [SecondCountableTopology X] [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover

variable {hi}

/-- Pieces of the regularization expressed in the chosen integration atlas. -/
abbrev Pieces (bx : AX.Pure (q+1+1))
    (α : letI := bx.charted; Section (E := H (q+1+1)) (M := X) 1) (Z : Set X) := by
  let := bx.charted
  let := bx.real ∞
  exact Piece (centers bx) α Z (2*(q+1))

variable {α : letI := bx.charted; Section (E := H (q+1+1)) (M := X) 1} {Z : Set X}

structure Reads (L : Pieces bx α Z) (a : PoleForm hi bx by') (m : X → ℂ) where
  Q : ResidueStalks.Patch i bx by'
  sub : letI := bx.charted; L.P.V ⊆ (branch hi Q L.j a).T
  pole : letI := bx.charted; EqOn L.P.Ξ (value hi Q L.j a) L.P.V
  scalar : letI := bx.charted; ∀ z ∈ L.P.V, m ((chosen bx L.j).symm z) =
    ∑ k ∈ L.P.s, (L.P.χ k z : ℂ) *
      ((L.P.gauge.t k)⁻¹ * L.P.value k z * L.P.gauge.T.ε z)

namespace Reads
variable {a : PoleForm hi bx by'} {m : X → ℂ} {L D : Pieces bx α Z}
    (r : Reads L a m) (t : Reads D a m)

theorem formula {z : H (q+1+1)} (hz : letI := bx.charted; z ∈ L.P.V) :
    letI := bx.charted
    L.P.A z = m ((chosen bx L.j).symm z) • value hi r.Q L.j a z := by
  let := bx.charted
  rw [r.scalar z hz,← r.pole hz,LaurentParallelPatch.A]
  ext v
  rw [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [LaurentParallelPatch.term,ContinuousAlternatingMap.smul_apply,
    Complex.real_smul,smul_eq_mul,mul_assoc]

include r t in
theorem agrees : letI := bx.charted; letI := bx.real ∞; L.A.Agrees D.A := by
  let := bx.charted
  let := bx.real ∞
  intro z hz hx
  let c := chosen bx L.j
  let d := chosen bx D.j
  let e := c.symm.trans d
  have hd : c.symm z ∈ d.source := hx.1
  have hd' : e z ∈ D.P.V := hx.2
  have hg : d.symm (e z) = c.symm z := d.left_inv hd
  have ha : value hi r.Q L.j a z =
      (value hi t.Q D.j a (e z)).compContinuousLinearMap (fderiv ℝ e z) :=
    PoleChart.agrees hi r.Q t.Q L.j D.j a z (r.sub hz) ⟨hd,t.sub hd'⟩
  change L.P.A z = (D.P.A (e z)).compContinuousLinearMap (fderiv ℝ e z)
  rw [r.formula hz,t.formula hd',hg,ha]
  rfl

end Reads
end PoleChart
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PoleChart.Reads.formula
#print axioms KT3.SerreRestriction.PoleChart.Reads.agrees