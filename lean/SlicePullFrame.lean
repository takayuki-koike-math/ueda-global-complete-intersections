import CIFrames
import FlatIdealLift

/-! # The first section and line frames on the intermediate space -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

def pullFirst (b : B.object ⟶ AX.object) (s : Fin (r+1) → Frame.sec M ⊤) :
    Fin 1 → Frame.sec (FlatIdeal.pull b M) ⊤ :=
  fun _ => PullbackStalk.pullSection (ringed b) M ⊤ (s 0)

theorem first_eval (b : B.object ⟶ AX.object) (s : Fin (r+1) → Frame.sec M ⊤)
    (e : Frame M W) (hz : b.val.base z ∈ W) (t : Fin 1) :
    components (pullFirst b s) (FlatIdeal.along b e) z t = components s e (b.val.base z) 0 := by
  let x : W := ⟨b.val.base z,hz⟩
  let y : FlatIdeal.pre b W := ⟨z,hz⟩
  refine (components_val (pullFirst b s) (FlatIdeal.along b e) le_rfl y t).trans
    (Eq.trans ?_ (components_val s e le_rfl x 0).symm)
  let u := val e le_rfl (resM le_top (s 0))
  refine Eq.trans (congrArg (B.object.value y) ?_) (LocRingSpC.remark_3_95 b (V := W) y u)
  have hr := PullbackStalk.pullSection_res (ringed b) M (show W ≤ ⊤ from le_top) (s 0)
  exact (congrArg (val (FlatIdeal.along b e) le_rfl) hr.symm).trans
    (FramePullback.triv_coord (ringed b) (LinePull.one e) le_rfl (resM le_top (s 0)) 0)

theorem ratio_along (b : B.object ⟶ AX.object)
    (e : Frame M W) (f : Frame M W') (hz : b.val.base z ∈ W) (hz' : b.val.base z ∈ W') :
    ratio (FlatIdeal.along b e) (FlatIdeal.along b f) z = ratio e f (b.val.base z) := by
  let x : ↥(W ⊓ W') := ⟨_,hz,hz'⟩
  let y : ↥(FlatIdeal.pre b W ⊓ FlatIdeal.pre b W') := ⟨z,hz,hz'⟩
  refine (ratio_val (FlatIdeal.along b e) (FlatIdeal.along b f) y).trans
    (Eq.trans ?_ (ratio_val e f x).symm)
  exact (congrArg (B.object.value y) (LinePull.transition (ringed b) e f
    le_rfl le_rfl (inf_le_left (b := W')) inf_le_right (fun _ h => h.1) (fun _ h => h.2))).trans
      (LocRingSpC.remark_3_95 b (V := W ⊓ W') y (coeff e f inf_le_left inf_le_right))

end
end KT3.CI
#print axioms KT3.CI.first_eval
#print axioms KT3.CI.ratio_along
