import LinearFrameNear

/-! # Holomorphic rescaling and the transition functions of the actual line -/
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
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

theorem ratio_on (a : Frame M V) (b : Frame M W)
    (h : T ≤ V) (k : T ≤ W) (z : T) :
    ratio a b z.val = AX.object.value z (coeff a b h k) := by
  let h' : T ≤ V ⊓ W := le_inf h k
  let y : ↥(V ⊓ W) := ⟨z.val,h' z.property⟩
  have e := FlatIdeal.narrow a b inf_le_left inf_le_right h'
  exact (ratio_val a b y).trans ((AX.object.value_res h' _ z).symm.trans
    (congrArg (AX.object.value z) e.symm))

theorem ratio_comp (a : Frame M V) (b : Frame M W) (c : Frame M T)
    (ha : x ∈ V) (hb : x ∈ W) (hc : x ∈ T) :
    ratio a b x * ratio b c x = ratio a c x := by
  let U := V ⊓ W ⊓ T
  let z : U := ⟨x,⟨ha,hb⟩,hc⟩
  have l : U ≤ V := inf_le_left.trans inf_le_left
  have m : U ≤ W := inf_le_left.trans inf_le_right
  have t : U ≤ T := inf_le_right
  change ratio a b z.val * ratio b c z.val = ratio a c z.val
  rw [ratio_on a b l m z,ratio_on b c m t z,ratio_on a c l t z,← map_mul,coeff_mul]

theorem frame_of_unit (a : Frame M V) (h : W ≤ V) {l : X → ℂ}
    (hl : ∀ x ∈ W, AX.Good l x) (hn : ∀ x ∈ W, l x ≠ 0) :
    ∃ b : Frame M W, ∀ x ∈ W, ratio a b x = l x := by
  let s := AX.ofGood W l hl
  have hs : IsUnit s := (Atlas.isUnit_iff (A := AX) (U := W) s).mpr
    (fun y => hn y.val y.property)
  obtain ⟨b,hb⟩ := FlatIdeal.prescribed a h hs.unit
  refine ⟨b,fun x hx => ?_⟩
  let z : W := ⟨x,hx⟩
  exact (ratio_on a b h le_rfl z).trans ((congrArg (AX.object.value z) hb).trans
    (Atlas.value (A := AX) (W := W) s z))

theorem ratio_rescale {V' W' : Opens X} (a : Frame M V) (b : Frame M W)
    (c : Frame M V') (d : Frame M W')
    (ha : x ∈ V) (hb : x ∈ W) (hc : x ∈ V') (hd : x ∈ W')
    (t : ℂ) (h : ratio a b x * ratio b d x = ratio a c x * t) :
    ratio c d x = t := by
  apply mul_left_cancel₀ (ratio_ne a c ha hc)
  rw [ratio_comp a c d ha hc hd,← h,ratio_comp a b d ha hb hd]

end
end KT3.CI
#print axioms KT3.CI.ratio_on
#print axioms KT3.CI.ratio_comp
#print axioms KT3.CI.frame_of_unit
#print axioms KT3.CI.ratio_rescale
