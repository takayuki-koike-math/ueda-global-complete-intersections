import MetricCenter
import MetricRead

/-! # Reading a residue patch at arbitrary ambient points

The same local generator and the same dual basis are used on and off
the divisor. The scalar display is the unitary partner of the constant
frame. Its scalar coordinate is one on the whole patch. -/

open CategoryTheory TopologicalSpace Opposite Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000


namespace KT3.ResidueStalks
open KT3.SerreTube KT3.DolbeaultExt KT3.SerreRestriction KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (P : Patch i bx by') {y : Y} (hy : i.val.base y ∈ P.U)
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : E ≃L[ℝ] H (q+1+1)) (M : B ≃L[ℝ] H (q+1))


open KT3.LaurentFamily.Transverse
open AnalyticGeometry.Adjunction ANNS.ScalarExteriorProduct
namespace Patch


open KT3.KahlerOne KT3.Step2Flat
variable {x : X} (hx : x ∈ P.U)

/-- The chart for the field of conormals off the divisor. -/
def gradient (x : X) : H (q+1+1) →L[ℂ] ℂ :=
  grad bx P.q (Atlas.extend (eqn P.a)) x

def differential (x : X) (L : E ≃L[ℝ] H (q+1+1)) :=
  readAlt L 1 (NormalWord.normal (P.gradient x))

def coefficient (x : X) (L : E ≃L[ℝ] H (q+1+1)) (a : PoleForm hi bx by') :=
  readAlt L (2*(q+1)) (Presentation.Form.point a (P.poleDisplay hi) x 0)

def divided (x : X) (L : E ≃L[ℝ] H (q+1+1)) (a : PoleForm hi bx by') :=
  normalQuotient (P.differential x L) (P.coefficient hi x L a) (L.symm P.w)

omit [T2Space X] [SecondCountableTopology X] in
theorem differential_apply (v : E) :
    oneToLinear (P.differential x L) v = P.gradient x (L v) := by
  rw [oneToLinear_apply,differential,readAlt,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact NormalWord.realize_normal _ _

omit [T2Space X] [SecondCountableTopology X] in
theorem differential_transverse (h : P.gradient x P.w ≠ 0) :
    oneToLinear (P.differential x L) (L.symm P.w) ≠ 0 := by
  rw [P.differential_apply,L.apply_symm_apply]
  exact h

/-- The display has the same chart as the one in the stalk calculation. -/
def ambientTest : (Forms AX).Inside ⊤ :=
  (IsUnitaryFlat.scalarPartners AX).inside
    ⟨IsUnitaryFlat.adapted P.ambientScalar (),le_top⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem test_unitary : UnitaryTest P.ambientTest :=
  ⟨⟨IsUnitaryFlat.adapted P.ambientScalar (),le_top⟩,
    (IsUnitaryFlat.trivial AX 1).identity_matrix P.ambientScalar (),rfl⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem scalar_one (x : X) :
    P.ambientTest.val.frame.read x (fun _ => 1) 0 = 1 := by
  let B := IsUnitaryFlat.scalarPartners AX
  let F := (ProductBundle.bundle AX 1).localFrame ()
  have h : x ∈ (ProductBundle.bundle AX 1).U () := Set.mem_univ x
  change (B.frame F).read x (fun _ => 1) 0 = 1
  rw [B.frame_read F h]
  unfold F
  rw [Presentation.write_localFrame _ h,ProductBundle.write]
  change (1 : ℂ) * (Pi.single 0 1 : H 1) 0 = 1
  rw [Pi.single_eq_same,one_mul]

def frames (hx : x ∈ P.U) : ReadingFrames hi bx by' x where
  c := P.ambientTest
  base := ⟨hx,Set.mem_univ x⟩
  unitary := P.test_unitary
  U := P.U
  r := P.a
  e := P.poleFrame hi
  h := fun _ h => h.1
  normalized := by
    intro y hy
    let F := recoveredFrame (bx := bx) (by' := by') hi P.a
    let B := Partners.evaluation (idealBundle hi bx by').data
    have hm : y ∈ P.U := hy.1
    have he : (show Module.Dual ℂ ((idealBundle hi bx by').V y) from
        (P.poleFrame hi).write y (Pi.single 0 1)) (idealValue hi bx by' P.a hm) =
        F.read y (idealValue hi bx by' P.a hm) 0 := B.frame_write F hm 0 _
    rw [P.scalar_one,he,← recoveredFrame_write hi P.a hm]
    rw [show recoveredFrame (bx := bx) (by' := by') hi P.a = F from rfl,
      F.read_write hm,Pi.single_eq_same]

include hy in
theorem at_center (a : PoleForm hi bx by') :
    P.divided hi (i.val.base y) L a =
      normalQuotient (readAlt L 1 (P.blade y)) (P.coefficientForm hi hy L a) (L.symm P.w) := by
  rfl

end Patch
end
end KT3.ResidueStalks

#print axioms KT3.ResidueStalks.Patch.differential_apply
#print axioms KT3.ResidueStalks.Patch.differential_transverse
#print axioms KT3.ResidueStalks.Patch.frames
#print axioms KT3.ResidueStalks.Patch.at_center
