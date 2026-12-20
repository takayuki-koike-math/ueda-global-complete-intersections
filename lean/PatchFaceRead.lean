import PatchBoundary
import PolarPoleGlue

/-! # Reading a pole from the residue patch in a smooth chart -/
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

open ANNS.ChapterIII HolBundle.Presentation ANNS.ChapterIII.ComplexGeometry.Atlas
set_option synthInstance.maxSize 65536

structure PatchFaceRead (C : Charts gx gy Ω P t) (j : C.F.C.Index) (z : C.F.E) where
  patch : ResidueStalks.Patch i bx by'
  mem : (C.F.C.chart j).symm z ∈ patch.U
  target : z ∈ (C.F.C.chart j).target
  L : C.F.E ≃L[ℝ] H (q+1+1)
  smooth : ContDiffOn ℝ ∞ (patch.frames hi mem).coord (patch.frames hi mem).domain
  linear : fderiv ℝ (patch.frames hi mem).coord z = L.toContinuousLinearMap
  transverse : patch.gradient ((C.F.C.chart j).symm z) patch.w ≠ 0

namespace PatchFaceRead
variable {hi gx gy} {C : Charts gx gy Ω P t} {j : C.F.C.Index} {z : C.F.E}
    (R : PatchFaceRead hi gx gy C j z)

def measured : MeasuredRead hi gx gy C j z :=
  ⟨R.patch.frames hi R.mem,R.target,R.L,R.smooth,R.linear⟩

abbrev K := R.measured.read

omit [T2Space Y] in
theorem plain : R.K.Plain :=
  ⟨R.measured.normalized,fun x _ => R.patch.scalar_one x⟩

def point := (C.F.C.chart j).symm z

omit [T2Space Y] in
theorem denominator :
    R.K.denominator z = Atlas.extend (eqn R.patch.a) ((C.F.C.chart j).symm z) :=
  R.K.denominator_eq R.K.J.center

omit [T2Space Y] in
theorem differential :
    dc R.K.denominator z = R.patch.differential ((C.F.C.chart j).symm z) R.L := by
  have hd := R.K.J.equation_diff (eqn R.K.r) R.K.h
  have hs := (R.K.J.smooth.contDiffAt (R.K.J.openT.mem_nhds R.K.J.center)).differentiableAt
    (by simp)
  ext v
  have he : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [he,← oneToLinear_apply,← oneToLinear_apply,dc_linear,R.patch.differential_apply]
  change fderiv ℝ (R.K.D.equation (eqn R.K.r) ∘ R.K.J.φ) z _ = _
  rw [fderiv_comp z (hd.restrictScalars ℝ) hs,(hd.hasFDerivAt.restrictScalars ℝ).fderiv,
    R.K.J.linear,R.K.J.value]
  rfl

omit [T2Space Y] in
theorem numerator :
    R.K.J.numerator R.K.e R.K.h a z =
      R.patch.coefficient hi ((C.F.C.chart j).symm z) R.L a := by
  rw [DisplayRead.Chart.numerator,pullLocal_value _ _ _ R.K.J.linear,R.K.J.value,
    ResidueStalks.Patch.coefficient]
  have h1 := Presentation.Form.point_change a
    (R.K.D.poleDisplay R.K.e R.K.h).val (R.patch.poleDisplay hi) R.K.D.base
    R.mem (by trivial) 0
  have h2 := Presentation.Form.point_change a
    (R.patch.poleDisplay hi) (R.patch.poleDisplay hi) R.mem R.mem (by trivial) 0
  have h := h1.trans h2.symm
  rw [Presentation.Form.point_eq a _ (R.K.D.poleDisplay R.K.e R.K.h).property R.K.D.base] at h
  rw [← h]
  rfl

end PatchFaceRead
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PatchFaceRead.differential
#print axioms KT3.SerreRestriction.PatchFaceRead.numerator
