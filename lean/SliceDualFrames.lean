import ANNS.ChapterII.RingedPic

/-! # Opposite frame coefficients determine dual Picard classes -/
open CategoryTheory TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open Descent Descent.Frame
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace KT3.VanishingPull
noncomputable section
universe u

theorem opposite {X : RingedSpace.{u}} {M N : Modules.Mod X}
    (hM : Modules.Invertible M) (hN : Modules.Invertible N)
    {J : Type u} {U : J → Opens X} (cov : iSup U = ⊤)
    (a : ∀ j, Frame M (U j)) (b : ∀ j, Frame N (U j))
    (he : ∀ j k {T : Opens X} (h : T ≤ U j) (l : T ≤ U k),
      coeff (a j) (a k) h l = coeff (b k) (b j) l h) :
    lineClass M hM = -lineClass N hN := by
  let c : Framing M := ⟨J,U,cov,a⟩
  let d : Framing N := ⟨J,U,cov,b⟩
  apply (remark_3_104 X).injective
  rw [map_neg,remark_3_104_apply hM c,remark_3_104_apply hN d,← Atlas.dual_cech]
  refine congrArg (leg (units X).obj 1 c.total)
    (cl_eq_mk c.a d.atlas.dual.a _ _ ?_)
  funext t
  exact congrArg Additive.ofMul (Units.ext (he (t 0) (t 1)
    (T := meet U t) (fun _ hx => hx 0) (fun _ hx => hx 1)))

end
end KT3.VanishingPull
#print axioms KT3.VanishingPull.opposite
