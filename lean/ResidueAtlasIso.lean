import ResidueAtlas
import ANNS.ChapterII.FramePullbackTransition
import ANNS.ChapterII.RankDescentTransport

/-! # Matching local residue frames from an isomorphism on the divisor

After pullback, restriction of scalars describes both the transition
functions and the coefficients of sections. Transport the pulled-back
frames along the isomorphism to identify the local construction with the
adjunction unit followed by direct image of that isomorphism.
-/

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame RankDescent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5800
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000

namespace KT3.ResidueStalks.ScalarRestriction.Matching
noncomputable section
variable {X Y : RingedSpace.{0}} (f : Y ⟶ X) {M : Modules.Mod X} {N : Modules.Mod Y}
  (hm : Modules.Rank M 1) (e : (Modules.inverse f).obj M ≅ N)

def transported {U : Opens X} (b : Triv M U 1) : Triv N (pre f U) 1 :=
  (FramePullback.triv f b).transport e.symm

theorem transported_transition {U V T : Opens X} (b : Triv M U 1) (c : Triv M V 1)
    (h : T ≤ U) (k : T ≤ V) :
    scalar f T (coeff b.lineFrame c.lineFrame h k) =
      coeff (transported f e b).lineFrame (transported f e c).lineFrame (mono f h) (mono f k) := by
  rw [Triv.line_change,Triv.line_change,transported,transported,Triv.transport_change]
  exact (congrArg (fun m ↦ m.val 0 0) (FramePullback.change f b c h k)).symm

/-- An isomorphism over the inverse image provides all the frame data. -/
def ofIso : Matching f M N where
  I := (Frames.ofRank hm).I
  U := (Frames.ofRank hm).U
  cover := (Frames.ofRank hm).cover
  simple j := ((Frames.ofRank hm).e j).lineFrame
  along j := (transported f e ((Frames.ofRank hm).e j)).lineFrame
  transition _ _ := transported_transition f e _ _ inf_le_left inf_le_right

theorem transported_section {U T : Opens X} (b : Triv M U 1) (h : T ≤ U)
    (a : sec M T) : val (transported f e b).lineFrame (mono f h)
      (((Modules.proposition_3_99_ii f).unit.app M ≫ (Modules.direct f).map e.hom).val.app (op T) a)
      = scalar f T (val b.lineFrame h a) := by
  let t := PullbackStalk.pullSection f M T a
  change (FramePullback.triv f b).coord (FramePullback.le f h)
    ((localIso e (pre f T)).symm (localIso e (pre f T) t)) 0 = _
  rw [LinearEquiv.symm_apply_apply]
  exact FramePullback.triv_coord f b h a 0

theorem ofIso_residue :
    (ofIso f hm e).residue = (Modules.proposition_3_99_ii f).unit.app M ≫
      (Modules.direct f).map e.hom := by
  symm
  apply (ofIso f hm e).residue_unique
  intro j T h a
  exact transported_section f e ((Frames.ofRank hm).e j) h a

theorem ofIso_adjoint : (ofIso f hm e).adjoint = e.hom := by
  apply (Modules.homEquiv f M N).injective
  exact (ofIso f hm e).via_unit.trans (ofIso_residue f hm e)

end
end KT3.ResidueStalks.ScalarRestriction.Matching

#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.ofIso
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.ofIso_residue
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.ofIso_adjoint