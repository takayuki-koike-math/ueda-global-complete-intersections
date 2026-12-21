import FlatIdealUnit
import FlatIdealChange
import NormalPicardAlong

/-! # Extend a specified frame on the closed subspace to an ambient frame -/
open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.FlatIdeal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {U V W : Opens X} {O : Opens Y} {y : Y}

open AnalyticGeometry.Cartier.Pullback

variable {M : Modules.Mod AX.object.space.toRingedSpace}

abbrev pull (i : A.object ⟶ AX.object) (M : Modules.Mod AX.object.space.toRingedSpace) :=
  (Modules.inverse (ringed i)).obj M

def along (i : A.object ⟶ AX.object) (e : Frame M U) : Frame (pull i M) (pre i U) :=
  LinePull.along (ringed i) e le_rfl

theorem along_coeff (e : Frame M U) (g : Frame M V) (h : V ≤ U) :
    coeff (along i e) (along i g) (mono i h) le_rfl =
      i.val.c.app (op V) (coeff e g h le_rfl) :=
  LinePull.transition (ringed i) e g le_rfl le_rfl h le_rfl (mono i h) le_rfl

include hi in
theorem liftFrame (hu : i.val.base y ∈ U) (ho : y ∈ O)
    (e : Frame M U) (z : Frame (pull i M) O) :
    ∃ V : Opens X, i.val.base y ∈ V ∧ V ≤ U ∧
      ∃ (g : Frame M V) (k : pre i V ≤ O), coeff (along i g) z le_rfl k = 1 := by
  obtain ⟨T,hy,m,k⟩ := small hi hu ho
  let s := Descent.Frame.trans (along i e) z (mono i m) k
  obtain ⟨V,h,hyV,t,ht⟩ := liftUnit hi hy s
  obtain ⟨g,hg⟩ := prescribed e (h.trans m) t
  refine ⟨V,hyV,h.trans m,g,(mono i h).trans k,?_⟩
  apply same (along i e) z (along i g) (mono i (h.trans m)) ((mono i h).trans k)
  exact (along_coeff (i := i) e g (h.trans m)).trans
    ((congrArg (i.val.c.app (op V)) hg).trans
    (ht.trans (narrow (along i e) z (mono i m) k (mono i h)).symm))

end
end KT3.FlatIdeal
#print axioms KT3.FlatIdeal.along_coeff
#print axioms KT3.FlatIdeal.liftFrame
