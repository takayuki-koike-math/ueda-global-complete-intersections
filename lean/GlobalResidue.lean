import ResidueTransformation
import ResiduePatchCover
import ResidueExact
import ResidueAdjoint

/-!
# Global residue and adjunction for a smooth hypersurface

All admissible patches are used at once, including patches off the image.
The first column in the local volume determinant is transverse.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical nonZeroDivisors
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Coherence
open KT3.IdealSequence KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace KT3.ResidueStalks
noncomputable section

open Descent.Frame ScalarRestriction
namespace Global
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {i : A.object ⟶ AX.object} [T2Space X] [SecondCountableTopology X] [Nonempty Y]
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (d+1)) (by' : A.Pure d)

include hi in
theorem cover : (⨆ P : Patch i bx by', P.U) = ⊤ := by
  refine top_unique fun x _ => Opens.mem_iSup.mpr ?_
  exact Patch.exists_at hi bx by' x

def data : ResidueAtlas i bx by' :=
  Matching.ofFrames i.val.toShHom (rank_one hi bx by').finite
    (fun P : Patch i bx by' => P.U) (cover hi bx by')
    (fun P => P.ambient) (fun P => P.a) (fun P => P.along hi) (Patch.law hi)

def residue : pole i bx ⟶ image i by' := (data hi bx by').residue

def adjunction :
    (Modules.inverse i.val.toShHom).obj (pole i bx) ≅ canonical by' :=
  (data hi bx by').adjunctionIso

theorem adjunction_residue :
    (Modules.proposition_3_99_ii i.val.toShHom).unit.app (pole i bx) ≫
      (Modules.direct i.val.toShHom).map (adjunction hi bx by').hom = residue hi bx by' :=
  (data hi bx by').adjunctionIso_residue

theorem adapted : Adapted (includePole i bx) (residue hi bx by') :=
  (data hi bx by').adapted hi

theorem exact_sequence :
    (ShortComplex.mk (includePole i bx) (residue hi bx by')
      (composite hi (adapted hi bx by').frames)).ShortExact :=
  (data hi bx by').exact_residue hi

def quotientIso : cokernel (includePole i bx) ≅ image i by' :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) (exact_sequence hi bx by').gIsCokernel

theorem quotient_residue : cokernel.π (includePole i bx) ≫ (quotientIso hi bx by').hom =
    residue hi bx by' :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (exact_sequence hi bx by').gIsCokernel WalkingParallelPair.one

open KT3.PoleFrame in
def Formula (r : pole i bx ⟶ image i by') : Prop :=
  ∀ (P : Patch i bx by') {T : Opens X} (h : T ≤ P.U) (z : sec (pole i bx) T),
    val (P.along hi) (ScalarRestriction.mono i.val.toShHom h) (r.val.app (op T) z) =
      scalar i.val.toShHom T (val P.ambient h (InternalHom.atOpen
        ((comparison (rank_one hi bx by').finite (Tangent.omega bx (d+1))).hom.val.app (op T) z)
        le_rfl (vec P.a h 1)))

theorem formula : Formula hi bx by' (residue hi bx by') :=
  Matching.ofFrames_residue i.val.toShHom (rank_one hi bx by').finite
    (fun P : Patch i bx by' => P.U) (cover hi bx by')
    (fun P => P.ambient) (fun P => P.a) (fun P => P.along hi) (Patch.law hi)

theorem unique (r : pole i bx ⟶ image i by') (hr : Formula hi bx by' r) :
    r = residue hi bx by' :=
  Matching.ofFrames_unique i.val.toShHom (rank_one hi bx by').finite
    (fun P : Patch i bx by' => P.U) (cover hi bx by')
    (fun P => P.ambient) (fun P => P.a) (fun P => P.along hi) (Patch.law hi) r hr

end Global
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.Global.adjunction_residue
#print axioms KT3.ResidueStalks.Global.adapted
#print axioms KT3.ResidueStalks.Global.exact_sequence
#print axioms KT3.ResidueStalks.Global.quotient_residue
#print axioms KT3.ResidueStalks.Global.formula
#print axioms KT3.ResidueStalks.Global.unique
