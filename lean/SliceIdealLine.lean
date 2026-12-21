import SliceEquation
import SliceUnit

/-! # The line of a global section vanishing simply on an embedded hypersurface -/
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


theorem equation_near (h : IsTransverse i bx s) (hz : NoOtherZeros i s)
    {x : X} (hx : x ∈ W) (e : Frame M W) (b : Frame (sheaf i) W) :
    ∃ V : Opens X, x ∈ V ∧ ∃ (e' : Frame M V) (b' : Frame (sheaf i) V), LocalEqn i s e' b' := by
  let w : AX.Ring W := val e le_rfl (resM le_top (s 0))
  have hm : w ∈ (defining i).onOpen W := by
    apply (vanishing_iff (A := Set.range i.val.base) (R := AX.object) (U := W) w).mpr
    rintro ⟨x,hx'⟩ ⟨p,rfl⟩
    exact (components_val s e le_rfl ⟨_,hx'⟩ 0).symm.trans
      (congrFun (h.at_frame p e hx').1 0)
  let f : Frame.sec (sheaf i) W := ⟨w,hm⟩
  let t : AX.Ring W := val b le_rfl f
  have he : ∀ y : W, components s e y.val 0 = AX.object.value y t * Atlas.extend (eqn b) y.val := by
    intro y
    have ew : w = t * eqn b := by
      exact (eqn_multiple b le_rfl f).trans
        (congrArg (fun z => t * z) (eqn_res b le_rfl))
    refine (components_val s e le_rfl y 0).trans ?_
    change AX.object.value y w = _
    rw [ew,map_mul]
    exact congrArg (fun z => AX.object.value y t * z) ((Atlas.value (eqn b) y).trans
      (Atlas.extend_eq (eqn b) y).symm)
  obtain ⟨V,l,hy,hu⟩ := FlatIdeal.unit_near hx t (simple_unit h hz hx e b t he)
  obtain ⟨b',hb⟩ := FlatIdeal.prescribed b l hu.unit
  refine ⟨V,hy,shrink e l,b',?_⟩
  have hv : val b l (vec b' le_rfl 1) = val b l (resM l f) :=
    hb.trans (val_res b le_rfl l f).symm
  have hv' : vec b' le_rfl 1 = resM l f :=
    (Framing.coord b l).injective hv
  refine (congrArg (fun u : Frame.sec (sheaf i) V => u.val) hv').trans ?_
  exact (val_res e le_rfl l (resM le_top (s 0))).symm.trans (by rw [Descent.res_comp]; rfl)

theorem ideal_class [T2Space X] [SecondCountableTopology X] (hi : ClosedEmbedding.Presentation i) (by' : A.Pure n)
    (hM : Modules.Invertible M) (h : IsTransverse i bx s) (hz : NoOtherZeros i s) :
    lineClass M hM = -lineClass (sheaf i) (rank_one hi bx by') := by
  apply line_of_localEqn (s := s)
  intro x
  obtain ⟨U,hu,⟨e⟩⟩ := slice_frame hM x
  obtain ⟨V,hv,⟨b⟩⟩ := slice_frame (M := sheaf i) (rank_one hi bx by') x
  exact equation_near h hz (show x ∈ U ⊓ V from ⟨hu,hv⟩)
    (shrink e inf_le_left) (shrink b inf_le_right)

end
end KT3.CI
#print axioms KT3.CI.equation_near
#print axioms KT3.CI.ideal_class
