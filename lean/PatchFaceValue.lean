import PatchFaceRead

/-! # Positive radius factorization in the local equation of a residue patch -/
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

def _root_.KT3.ResidueStalks.Patch.ambientAnti (Q : ResidueStalks.Patch i bx by')
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : X) (L : E ≃L[ℝ] H (q+1+1)) (u : HolOne bx) : Form E 1 :=
  readAlt L 1 (Presentation.Form.point (antiForm bx u) Q.ambientScalar x 0)

namespace PatchFaceRead
variable {hi gx gy} {C : Charts gx gy Ω P t} {j : C.F.C.Index} {z : C.F.E}
    (R : PatchFaceRead hi gx gy C j z)

omit [T2Space Y] in
theorem anti :
    R.K.D.anti (antiForm bx u) =
      R.patch.ambientAnti ((C.F.C.chart j).symm z) R.L u := by
  let x := (C.F.C.chart j).symm z
  have he : R.K.D.a.val.coefficient R.patch.ambientScalar 0 0 x = 1 := by
    let F := (ProductBundle.bundle AX 1).localFrame ()
    have h : x ∈ (ProductBundle.bundle AX 1).U () := Set.mem_univ x
    have hw : F.write x (Pi.single 0 1) = (fun _ => 1) := by
      unfold F
      rw [Presentation.write_localFrame _ h,ProductBundle.write]
      funext m
      rw [Subsingleton.elim m 0,LinearMap.id_apply,Pi.single_eq_same]
    change R.patch.ambientTest.val.frame.read x (F.write x (Pi.single 0 1)) 0 = 1
    rw [hw,R.patch.scalar_one]
  have h1 := Presentation.Form.point_change (antiForm bx u)
    R.K.D.a.val R.patch.ambientScalar R.K.D.base R.mem (by trivial) 0
  rw [Fin.sum_univ_one,he,one_smul] at h1
  have h2 := DolbeaultPull.read_change (antiForm bx u)
    R.patch.ambientScalar R.patch.ambientScalar R.mem R.mem (by trivial)
  have h := h1.trans h2.symm
  rw [DisplayRead.anti,h]
  rfl

omit [T2Space Y] in
theorem factor :
    R.patch.coefficient hi ((C.F.C.chart j).symm z) R.L a =
      left (R.patch.differential ((C.F.C.chart j).symm z) R.L)
        (R.patch.divided hi ((C.F.C.chart j).symm z) R.L a) := by
  rw [ResidueStalks.Patch.divided,← R.numerator]
  exact R.K.J.numerator_factor (b := bx) R.K.e R.K.h (eqn R.K.r) a _
    R.differential.symm _ (R.patch.differential_transverse R.L R.transverse)

omit [T2Space Y] in
theorem pole_eq :
    R.K.poleValue a z =
      (Atlas.extend (eqn R.patch.a) ((C.F.C.chart j).symm z))⁻¹ •
        left (R.patch.differential ((C.F.C.chart j).symm z) R.L)
          (R.patch.divided hi ((C.F.C.chart j).symm z) R.L a) := by
  rw [PolarRead.poleValue,R.denominator,R.numerator,R.factor]

variable {y : Y} {l : ℝ}
    (R : PatchFaceRead hi gx gy C (C.j y l) (C.y y l))

omit [T2Space Y] in
/-- Only the value of the local ideal equation, the conormal and the
product in the ambient chart are compared to the normal model. -/
theorem onFace
    (hw : P.w y (t • Normal.dir l) =
      Atlas.extend (eqn R.patch.a) ((C.F.C.chart (C.j y l)).symm (C.y y l)))
    (hd : (C.T y l).dw =
      R.patch.differential ((C.F.C.chart (C.j y l)).symm (C.y y l)) R.L)
    (hu : (C.T y l).u = wedge
      (R.patch.divided hi ((C.F.C.chart (C.j y l)).symm (C.y y l)) R.L a)
      (R.patch.ambientAnti ((C.F.C.chart (C.j y l)).symm (C.y y l)) R.L u)) :
    R.measured.read.OnFace u a := by
  refine ⟨R.denominator.trans hw.symm,hd.trans R.differential.symm,R.L.symm R.patch.w,?_,?_⟩
  · rw [hd]
    exact R.patch.differential_transverse R.L R.transverse
  · change (C.T y l).u = wedge (R.K.quotient a (R.L.symm R.patch.w)) (R.K.D.anti _)
    rw [PolarRead.quotient,R.anti,R.numerator,hd]
    exact hu

end PatchFaceRead
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PatchFaceRead.anti
#print axioms KT3.SerreRestriction.PatchFaceRead.pole_eq
#print axioms KT3.SerreRestriction.PatchFaceRead.onFace
