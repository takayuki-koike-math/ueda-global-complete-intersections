import SliceTransverse
import SliceLocusRegular
import CIFormal

/-! # The zero set and the restricted line class on a slice -/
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

open AnalyticGeometry

def NoOtherZeros (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    {k : ℕ} (s : Fin k → Frame.sec M ⊤) : Prop :=
  ∀ (x : X) (U : Opens X) (a : Frame M U), x ∈ U → components s a x = 0 →
    ∃ p : Y, i.val.base p = x

theorem pullFirst_zero (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (v : H r) (hb : ∀ z : Z, b.val.base z ∈ locus s v) (hin : Function.Injective b.val.base)
    (he : ∀ y : Y, b.val.base (a.val.base y) = i.val.base y) :
    NoOtherZeros a (pullFirst b s) := by
  intro z T e ht hw
  obtain ⟨U,hx,⟨f⟩⟩ := slice_frame hM (b.val.base z)
  have h0 : components s f (b.val.base z) 0 = 0 := by
    rw [← first_eval b s f hx 0,components_change _ _ e
      (show z ∈ FlatIdeal.pre b U from hx) ht,hw,smul_zero]
    rfl
  have h1 := (on_ray v _).mp ((mem_locus s v f hx).mp (hb z))
  rw [h0,zero_smul] at h1
  obtain ⟨p,hp⟩ := hz _ _ f hx h1
  exact ⟨p,hin ((he p).trans hp)⟩

theorem pull_class (hM : Modules.Invertible M) (e : a ≫ b = i) :
    Intersection.restrictLine a
      (lineClass (FlatIdeal.pull b M) (FramePullback.invertible (ringed b) hM)) =
        Intersection.restrictLine i (lineClass M hM) := by
  rw [← e,Intersection.restrict_comp,Intersection.restrict_apply b hM]

theorem NonTorsion.along {hM : Modules.Invertible M} (nt : NonTorsion i hM)
    (e : a ≫ b = i) : NonTorsion a (FramePullback.invertible (ringed b) hM) := by
  intro d hd
  exact fun h => nt d hd ((congrArg (fun l => d • l) (pull_class hM e)).symm.trans h)

def LineAtlas.along (D : LineAtlas i (r+1)) (a : A.object ⟶ B.object)
    (b : B.object ⟶ AX.object) (he : ∀ y : Y, b.val.base (a.val.base y) = i.val.base y) :
    LineAtlas a 1 where
  M := FlatIdeal.pull b D.M
  inv := FramePullback.invertible (ringed b) D.inv
  s := pullFirst b D.s
  G p := FlatIdeal.pre b (D.G p)
  frame p := FlatIdeal.along b (D.frame p)
  center p := show b.val.base (a.val.base p) ∈ D.G p from (he p).symm ▸ D.center p
  unit j k p hj hk := by
    change b.val.base (a.val.base p) ∈ D.G j at hj
    change b.val.base (a.val.base p) ∈ D.G k at hk
    change ‖ratio (FlatIdeal.along b (D.frame j)) (FlatIdeal.along b (D.frame k))
      (a.val.base p)‖ = 1
    rw [ratio_along b (D.frame j) (D.frame k) hj hk,he p]
    rw [he p] at hj hk
    exact D.unit j k p hj hk

end
end KT3.CI
#print axioms KT3.CI.pullFirst_zero
#print axioms KT3.CI.pull_class
#print axioms KT3.CI.NonTorsion.along
#print axioms KT3.CI.LineAtlas.along
