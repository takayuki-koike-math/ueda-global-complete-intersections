import SliceIdealPower
import CIFrames
import FlatIdealLift

/-! # Restriction of the overlap errors to every order -/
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

open KT3.IdealSequence QuotientCoherence

theorem order_along (he : ∀ y : Y, b.val.base (a.val.base y) = i.val.base y)
    {d : ℕ} {g : X → ℂ} (h : IdealOrder i (i.val.base p) d g) :
    IdealOrder a (a.val.base p) d (fun z => g (b.val.base z)) := by
  have ht : Set.MapsTo b.val.base (Set.range a.val.base) (Set.range i.val.base) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y,(he y).symm⟩
  rw [← he p] at h
  obtain ⟨U,hx,s,hs,hm⟩ := h
  let V := FlatIdeal.pre b U
  refine ⟨V,hx,b.val.c.app (op U) s,?_,?_⟩
  · filter_upwards [b.val.base.hom.continuous.continuousAt.eventually hs,
      V.isOpen.eventually_mem (show a.val.base p ∈ V from hx)] with z hz hv
    let y : V := ⟨z,hv⟩
    let x : U := ⟨b.val.base z,hv⟩
    exact hz.trans ((Atlas.extend_eq s x).trans ((Atlas.value s x).symm.trans
      ((LocRingSpC.remark_3_95 b (V := U) y s).symm.trans
        ((Atlas.value (A := B) (W := V) (b.val.c.app (op U) s) y).trans
          (Atlas.extend_eq (A := B) (W := V) (b.val.c.app (op U) s) y).symm))))
  · have hm' := VanishingPull.map_pow_le b ht (a.val.base p) d
    have hmem := (Ideal.map_le_iff_le_comap.mp hm') hm
    have e := AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply b.val.toHom U
      (a.val.base p) hx s
    exact e ▸ (show b.val.toHom.stalkMap (a.val.base p)
        (AX.object.space.presheaf.germ U _ hx s) ∈ (defining a).atPoint (a.val.base p) ^ d from hmem)

end
end KT3.CI
#print axioms KT3.CI.order_along
