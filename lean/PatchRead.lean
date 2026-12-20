import TwistPoleInclusion
import CentralLeading
import ResidueLogFormula

/-! # Reading a residue patch in its given coordinates

The recovered ideal bundle has a basis on the whole patch given by the
section corresponding to the chosen generator of the ideal. Its partner
frame is the pole frame. Neither frame is restricted to the complement.
-/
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

section Frame
variable {U : Opens X} {x : X}

private theorem ideal_nonzero (r : Descent.Frame (sheaf i) U) (hx : x ∈ U) :
    idealValue hi bx by' r hx ≠ 0 := by
  obtain ⟨F⟩ := ReadingFrames.exists_at hi bx by' x
  have he := idealValue_change (hi := hi) (bx := bx) (by' := by') F.r r (F.h F.base) hx
  intro hz
  have hf := F.normalized x F.base
  rw [he,hz,smul_zero,map_zero] at hf
  have h : F.c.val.frame.read x (fun _ => 1) = 0 := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact hf.symm
  have e := F.c.val.frame.write_read (F.c.val.valid F.base) (fun _ => 1)
  rw [h,map_zero] at e
  exact zero_ne_one (congrFun e 0)

omit [T2Space X] [SecondCountableTopology X] in
private theorem line_span {R : HolBundle.Object AX 1} {b : R.V x} (hb : b ≠ 0) (z : R.V x) :
    ∃ c : ℂ, z = c • b := by
  obtain ⟨j,hj⟩ := R.data.cover x
  have he : R.data.read j x b 0 ≠ 0 := by
    intro h
    have h0 : R.data.read j x b = 0 := funext fun k => by
      rw [show k = 0 from Subsingleton.elim _ _]
      exact h
    apply hb
    rw [← R.data.write_read hj b,h0,map_zero]
  refine ⟨R.data.read j x z 0 / R.data.read j x b 0,?_⟩
  apply (R.data.frameEquiv j x hj).injective
  change R.data.read j x z = R.data.read j x _
  rw [map_smul]
  funext k
  rw [show k = 0 from Subsingleton.elim _ _]
  exact (div_mul_cancel₀ _ he).symm

def idealBasis (r : Descent.Frame (sheaf i) U) (z : U) :
    Module.Basis (Fin 1) ℂ ((idealBundle hi bx by').V z.val) :=
  Module.Basis.mk (v := fun _ => idealValue hi bx by' r z.property)
    (by
      apply Fintype.linearIndependent_iff.mpr
      intro f e j
      rw [Fin.sum_univ_one] at e
      rw [show j = 0 from Subsingleton.elim _ _]
      exact (smul_eq_zero.mp e).resolve_right (ideal_nonzero hi r z.property))
    (by
      intro v _
      obtain ⟨c,rfl⟩ := line_span (R := idealBundle hi bx by') (ideal_nonzero hi r z.property) v
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))

theorem idealBasis_eq (r : Descent.Frame (sheaf i) U) (z : U) (j : Fin 1) :
    idealBasis (bx := bx) (by' := by') hi r z j = idealValue hi bx by' r z.property := by
  rw [idealBasis,Module.Basis.mk_apply]

def recoveredFrame (r : Descent.Frame (sheaf i) U) : (idealBundle hi bx by').data.Frame U where
  basis := idealBasis hi r
  sections j := by
    simp_rw [idealBasis_eq]
    exact (idealBundle hi bx by').data.ev_section
      ((idealIso hi bx by').hom.val.app (op U) (vec r le_rfl 1))

theorem recoveredFrame_write (r : Descent.Frame (sheaf i) U) (hx : x ∈ U) :
    (recoveredFrame (bx := bx) (by' := by') hi r).write x (Pi.single 0 1) =
      idealValue hi bx by' r hx :=
  ((recoveredFrame (bx := bx) (by' := by') hi r).column hx 0).trans (idealBasis_eq hi r ⟨x,hx⟩ 0)

end Frame

namespace Patch

def poleFrame : (dualPresentation (idealBundle hi bx by')).Frame P.U :=
  (Partners.evaluation (idealBundle hi bx by').data).frame (recoveredFrame hi P.a)

def ambientScalar : (line AX).data.Display :=
  ⟨⟨_,bx.coord P.q⟩,bx.admitted P.q,⊤,(ProductBundle.bundle AX 1).localFrame (),
    P.U,P.sourceX,le_top⟩

def alongScalar : (line A).data.Display :=
  ⟨⟨_,by'.coord P.p⟩,by'.admitted P.p,⊤,(ProductBundle.bundle A 1).localFrame (),
    ScalarRestriction.pre i.val.toShHom P.U,P.sourceY,le_top⟩

def J : DisplayRead (line AX) E (i.val.base y) := ⟨⟨P.ambientScalar,le_top⟩,hy,L⟩

def D : DisplayRead (line A) B y := ⟨⟨P.alongScalar,le_top⟩,hy,M⟩

def poleDisplay : (dualPresentation (idealBundle hi bx by')).Display :=
  ⟨⟨_,bx.coord P.q⟩,bx.admitted P.q,P.U,P.poleFrame hi,P.U,P.sourceX,le_rfl⟩

def holGenerator : sec (pole i bx) P.U :=
  generator bx (idealIso hi bx by') (P.poleDisplay hi)

end Patch
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.recoveredFrame_write
#print axioms KT3.ResidueStalks.Patch.holGenerator
