import NormalPicardFrame
import ANNS.ChapterIII.IntersectionPicard

/-! # Evaluation of pulled-back transitions on an arbitrary open subfamily -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame OrderedCech
open AnalyticGeometry.Cartier.Pullback
open scoped Classical
namespace KT3.LinePull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

private theorem coeff_res {S : AlgebraicGeometry.RingedSpace.{0}} {F : Modules.Mod S}
    {U V T D : Opens S} (a : Frame F U) (b : Frame F V)
    (h : T ≤ U) (k : T ≤ V) (m : D ≤ T) :
    coeff a b (m.trans h) (m.trans k) = resR m (coeff a b h k) := by
  rw [coeff,coeff,← val_res,← vec_res,map_one (resR m)]

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    (i : A.object ⟶ AX.object) {J : Type} {O : J → Opens Y} {W : J → Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    (b : ∀ j, Frame M (W j)) (trace : ∀ j p, i.val.base p ∈ W j ↔ p ∈ O j)

def frames (j : J) : Frame ((Modules.inverse (ringed i)).obj M) (O j) :=
  along (ringed i) (b j) (fun _ h => (trace j _).mpr h)

def coeffAt (j k : J) : X → ℂ :=
  Atlas.extend (A := AX) (W := W j ⊓ W k) (coeff (b j) (b k) inf_le_left inf_le_right)

theorem restricted_coeff (j k : J) (T : Opens Y) (hj : T ≤ O j) (hk : T ≤ O k) (p : T) :
    A.object.value (U := T) p (coeff (frames i b trace j) (frames i b trace k) hj hk) =
      coeffAt b j k (i.val.base p.val) := by
  let U := W j ⊓ W k
  let V : Opens Y := (Opens.map i.val.base).obj U
  have hvj : V ≤ O j := fun _ hy => (trace j _).mp hy.1
  have hvk : V ≤ O k := fun _ hy => (trace k _).mp hy.2
  have he : T ≤ V := fun _ hy => ⟨(trace j _).mpr (hj hy),(trace k _).mpr (hk hy)⟩
  let s : AX.Ring U := coeff (b j) (b k) inf_le_left inf_le_right
  have hc : coeff (frames i b trace j) (frames i b trace k) hvj hvk =
      FramePullback.ringMap (ringed i) U s :=
    transition (ringed i) (b j) (b k) _ _ inf_le_left inf_le_right hvj hvk
  have hr : coeff (frames i b trace j) (frames i b trace k) hj hk =
      resR he (FramePullback.ringMap (ringed i) U s) := by
    rw [← hc]
    exact coeff_res (frames i b trace j) (frames i b trace k) hvj hvk he
  rw [hr]
  let y : V := ⟨p.val,he p.property⟩
  let x : U := ⟨i.val.base p.val,he p.property⟩
  exact (A.object.value_res he (i.val.c.app (op U) s) p).trans
    ((LocRingSpC.remark_3_95 i (V := U) y s).trans
      ((Atlas.value (A := AX) (W := U) s x).trans (Atlas.extend_eq s x).symm))

end
end KT3.LinePull
#print axioms KT3.LinePull.frames
#print axioms KT3.LinePull.restricted_coeff
