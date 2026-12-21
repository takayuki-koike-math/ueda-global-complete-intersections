import SliceZero
import SliceDualFrames
import IdealFrameGradient
import IdealRank
import VolumeFrame

/-! # Duality from matching local equations -/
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
    {s : Fin 1 → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

open AnalyticGeometry KT3.IdealSequence
open KT3.ResidueStalks.VolumeFrame (shrink)
variable {bx : AX.Pure (n+1)}


def LocalEqn (i : A.object ⟶ AX.object)
    (s : Fin 1 → Frame.sec M ⊤) (e : Frame M W) (f : Frame (sheaf i) W) : Prop :=
  eqn f = val e le_rfl (resM le_top (s 0))

theorem LocalEqn.sub {e : Frame M W} {f : Frame (sheaf i) W}
    (h : LocalEqn i s e f) (k : W' ≤ W) :
    (vec f k 1).val = val e k (resM le_top (s 0)) := by
  rw [← eqn_res f k,show eqn f = _ from h]
  exact (val_res e le_rfl k _).symm.trans (by rw [Descent.res_comp])

theorem LocalEqn.opposite {e : Frame M W} {f : Frame (sheaf i) W}
    {a : Frame M W'} {b : Frame (sheaf i) W'}
    (h : LocalEqn i s e f) (k : LocalEqn i s a b) {T : Opens X} (l : T ≤ W) (m : T ≤ W') :
    coeff e a l m = coeff b f m l := by
  have eq : vec f l 1 = coeff e a l m • vec b m 1 := by
    apply Subtype.ext
    change (show R AX.object.space.toRingedSpace T from (vec f l 1).val) =
      coeff e a l m * (show R AX.object.space.toRingedSpace T from (vec b m 1).val)
    rw [h.sub l,k.sub m,coeff,mul_comm,← smul_eq_mul,← map_smul,← map_smul,
      smul_eq_mul,mul_one,vec_val]
  unfold coeff
  rw [eq,map_smul,val_vec,smul_eq_mul,mul_one]
  rfl

theorem line_of_localEqn (hM : Modules.Invertible M) (hr : Modules.Invertible (sheaf i))
    (h : ∀ x : X, ∃ W : Opens X, x ∈ W ∧
      ∃ (e : Frame M W) (f : Frame (sheaf i) W), LocalEqn i s e f) :
    lineClass M hM = -lineClass (sheaf i) hr := by
  choose W hw e f he using h
  have cov : iSup W = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hw x⟩
  exact VanishingPull.opposite hM hr cov e f (fun j k => (he j).opposite (he k))

end
end KT3.CI
#print axioms KT3.CI.LocalEqn.sub
#print axioms KT3.CI.LocalEqn.opposite
#print axioms KT3.CI.line_of_localEqn
