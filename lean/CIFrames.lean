import CIOverlapType
import CISelection
import CINormalized

/-! # The finite-type hypothesis without any choice of product coordinates -/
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
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
variable {M : Modules.Mod AX.object.space.toRingedSpace} {s : Fin r → Frame.sec M ⊤}

/-- Holomorphic line frames on open sets of X, flat along Y. The base
patches may be smaller than their traces. No coordinates are specified. -/
structure Frames (i : A.object ⟶ AX.object) (M : Modules.Mod AX.object.space.toRingedSpace)
    (U : J → Opens Y) where
  W : J → Opens X
  frame : ∀ j, Frame M (W j)
  sub : ∀ j p, p ∈ U j → i.val.base p ∈ W j
  unit : ∀ j k p, i.val.base p ∈ W j → i.val.base p ∈ W k →
    ‖ratio (frame j) (frame k) (i.val.base p)‖ = 1

def Frames.OfType (B : Frames i M U) (s : Fin r → Frame.sec M ⊤)
    (l : ℕ) (u : J → X → H r) : Prop :=
  (∀ j p, p ∈ U j → SameFirst AX (u j) (components s (B.frame j)) (i.val.base p)) ∧
    ∀ j k p, p ∈ U j → p ∈ U k → ∀ a, IdealOrder i (i.val.base p) (l+1)
      (fun x => ratio (B.frame j) (B.frame k) (i.val.base p) * u k x a - u j x a)

def HasType (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    (s : Fin r → Frame.sec M ⊤) (l : ℕ) : Prop :=
  ∃ (K : Type) (V : K → Opens Y), iSup V = ⊤ ∧ ∃ B : Frames i M V, ∃ u, B.OfType s l u

/-- Both the cover and the frames are allowed to depend on the order. -/
def InfiniteType (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    (s : Fin r → Frame.sec M ⊤) : Prop := ∀ l : ℕ, 0 < l → HasType i s l

namespace Cover
variable (P : Cover D n U)

def frames : Frames i D.M U where
  W j := D.G (P.g j)
  frame j := D.frame (P.g j)
  sub := P.sub
  unit j k p := D.unit (P.g j) (P.g k) p

theorem ofType_iff (l : ℕ) (u : J → X → H r) :
    P.frames.OfType D.s l u ↔ P.AmbientType l u := by
  have e : (∀ j p, p ∈ U j → SameFirst AX (u j)
      (components D.s (P.frames.frame j)) (i.val.base p)) ↔ P.FixedFrame u :=
    (forall_congr' fun j => (P.normalized_iff j (u j)).symm).trans P.fixed_iff.symm
  unfold Frames.OfType AmbientType
  rw [e]
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun j => forall_congr' fun k => forall_congr' fun p =>
    forall_congr' fun hj => forall_congr' fun hk => ?_
  rw [P.read hj hk]
  rfl

theorem hasType (cov : iSup U = ⊤) {l : ℕ} {u : J → X → H r} (h : P.AmbientType l u) :
    HasType i D.s l := ⟨J,U,cov,P.frames,u,(P.ofType_iff _ _).mpr h⟩

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.ofType_iff
#print axioms KT3.CI.Cover.hasType
