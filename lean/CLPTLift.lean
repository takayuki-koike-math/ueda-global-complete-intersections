import ANNS.ChapterII.SplittingSheaf
import ANNS.ChapterII.RingedGlue
import ANNS.ChapterIII.SerreSheafGroup

/-! # Lifting compatible local sections modulo a subsheaf

The quotient sections glue. The degree-one vanishing lifts their glued
image, and left exactness on each open then gives the correction terms.
No acyclicity condition on intersections is required. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame
open scoped Classical
namespace KT3.CI.CLPT
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536
attribute [local instance] ANNS.ChapterII.sections_additive

section
variable {X : RingedSpace.{0}} {K M N : Modules.Mod X}
    (f : K ⟶ M) [Mono f] {T V : Opens X}

theorem quotient_test (s t : sec M T) :
    (cokernel.π f).val.app (op T) s = (cokernel.π f).val.app (op T) t ↔
      ∃ b : sec K T, f.val.app (op T) b = s - t := by
  let F := SheafOfModules.evaluation.{0} (Modules.ring X) (op T)
  let D := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have he : (D.map F).Exact :=
    (ShortComplex.exact_cokernel f).map_of_mono_of_preservesKernel F
      (show Mono f from inferInstance) inferInstance
  rw [← sub_eq_zero,← map_sub]
  change (F.map (cokernel.π f)).hom (s-t) = 0 ↔ s-t ∈ LinearMap.range (F.map f).hom
  rw [show LinearMap.range (F.map f).hom = LinearMap.ker (F.map (cokernel.π f)).hom
    from he.moduleCat_range_eq_ker]
  rfl

theorem res_apply (g : M ⟶ N) (h : V ≤ T) (s : sec M T) :
    resM h (g.val.app (op T) s) = g.val.app (op V) (resM h s) :=
  (PresheafOfModules.naturality_apply g.val (homOfLE h).op s).symm

end

variable {X : TopCat.{0}} {AX : Atlas X} {K M : Serre.Coefficients AX}
    (f : K ⟶ M) [Mono f] (hz : Subsingleton (Serre.Group AX K 1))
    {J : Type} {U : J → Opens X} (cov : iSup U = ⊤) (s : ∀ j, sec M (U j))

include hz cov

theorem lift (he : ∀ j k, ∃ b : sec K (U j ⊓ U k),
    f.val.app (op (U j ⊓ U k)) b = resM inf_le_left (s j) - resM inf_le_right (s k)) :
    ∃ S : sec M ⊤, ∀ j, ∃ b : sec K (U j),
      f.val.app (op (U j)) b = s j - resM le_top S := by
  let R := Modules.ring AX.object.space.toRingedSpace
  let g := cokernel.π f
  have img : ∃ t : sec (cokernel f) ⊤, ∀ j,
      resM le_top t = g.val.app (op (U j)) (s j) := by
    refine (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{0} R).obj (cokernel f))
      U ⊤ (fun _ => homOfLE le_top) cov.ge (fun j => g.val.app (op (U j)) (s j)) ?_).exists
    intro j k
    change resM inf_le_left (g.val.app (op (U j)) (s j)) =
      resM inf_le_right (g.val.app (op (U k)) (s k))
    rw [res_apply,res_apply]
    exact (quotient_test f _ _).mpr (he j k)
  obtain ⟨t,ht⟩ := img
  let D := ShortComplex.mk f g (cokernel.condition f)
  have hd : D.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  have surj : Function.Surjective (g.val.app (op ⊤)) :=
    Splitting.epi_of_H1_zero hd (ModuleCat.isZero_iff_subsingleton.mpr hz)
  obtain ⟨S,hS⟩ := surj t
  refine ⟨S,fun j => (quotient_test f _ _).mp ?_⟩
  exact (ht j).symm.trans ((congrArg (resM (M := cokernel f) (le_top : U j ≤ ⊤))
    hS.symm).trans (res_apply g le_top S))

/-- Membership in the image may be checked on an open neighborhood
of each point of each double intersection. -/
theorem lift_local (he : ∀ j k (x : X), x ∈ U j → x ∈ U k →
    ∃ (W : Opens X) (hj : W ≤ U j) (hk : W ≤ U k) (b : sec K W), x ∈ W ∧
      f.val.app (op W) b = resM hj (s j) - resM hk (s k)) :
    ∃ S : sec M ⊤, ∀ j, ∃ b : sec K (U j),
      f.val.app (op (U j)) b = s j - resM le_top S := by
  apply lift f hz cov s
  intro j k
  let T := U j ⊓ U k
  choose W hj hk b hm hb using fun x : ↥T => he j k x x.property.1 x.property.2
  have cover : T ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
  have sub (x : ↥T) : W x ≤ T := le_inf (hj x) (hk x)
  apply (quotient_test f _ _).mp
  let R := Modules.ring AX.object.space.toRingedSpace
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{0} R).obj (cokernel f))
    W T (fun x => homOfLE (sub x)) cover _ _ ?_
  intro x
  let g := cokernel.π f
  change resM (sub x) (g.val.app (op T) (resM inf_le_left (s j))) =
    resM (sub x) (g.val.app (op T) (resM inf_le_right (s k)))
  rw [res_apply,res_apply,res_comp,res_comp]
  exact (quotient_test f _ _).mpr ⟨b x,hb x⟩

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.quotient_test
#print axioms KT3.CI.CLPT.res_apply
#print axioms KT3.CI.CLPT.lift
#print axioms KT3.CI.CLPT.lift_local
