import DPFlagLift

/-! # §5. Coordinates and sections of tensor powers

Use the ANNS line bundle powers and transport frames through the tensor
comparison isomorphism at each step. The powers of the given sections
are glued as sections of those same bundles.
-/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open CLPT CLPT.BundleFrame

variable {X : TopCat.{0}} {AX : Atlas X} {U V T : Opens X} {x : X}
    {L : HolBundle.Object AX 1}

/-- The frame e raised to a nonnegative tensor power. -/
def powerFrame (e : Frame L.sheaf U) : (d : ℕ) → Frame (Line.power L d).sheaf U
  | 0 => move (ProductBundle.lineIso AX) (Iso.refl _)
  | d+1 => move (Presentation.Tensor.iso (Line.power L d).data L.data).symm
      (kFrame L.rank.finite (powerFrame e d) e)

theorem power_coeff (e : Frame L.sheaf U) (f : Frame L.sheaf V)
    (h : T ≤ U) (k : T ≤ V) (d : ℕ) :
    coeff (powerFrame e d) (powerFrame f d) h k = coeff e f h k ^ d := by
  induction d with
  | zero =>
    rw [powerFrame,powerFrame,move_coeff,pow_zero]
    rfl
  | succ d ih =>
    rw [powerFrame,powerFrame,move_coeff,kCoeff,ih,pow_succ]

theorem power_ratio (e : Frame L.sheaf U) (f : Frame L.sheaf V)
    (hx : x ∈ U) (hy : x ∈ V) (d : ℕ) :
    ratio (powerFrame e d) (powerFrame f d) x = ratio e f x ^ d := by
  let z : ↥(U ⊓ V) := ⟨x,hx,hy⟩
  rw [ratio_val _ _ z,ratio_val _ _ z,power_coeff,map_pow]

def localPower (s : sec L.sheaf ⊤) (e : Frame L.sheaf U) (d : ℕ) :
    sec (Line.power L d).sheaf U :=
  vec (powerFrame e d) le_rfl (val e le_rfl (resM le_top s) ^ d)

theorem localPower_val (s : sec L.sheaf ⊤) (e : Frame L.sheaf U) (d : ℕ) (h : T ≤ U) :
    val (powerFrame e d) h (resM h (localPower s e d)) =
      val e h (resM le_top s) ^ d := by
  rw [val_res _ le_rfl h,localPower,val_vec,map_pow,← val_res,Descent.res_comp]

theorem localPower_agree (s : sec L.sheaf ⊤) (e : Frame L.sheaf U) (f : Frame L.sheaf V)
    (d : ℕ) (h : T ≤ U) (k : T ≤ V) :
    resM h (localPower s e d) = resM k (localPower s f d) := by
  apply (Framing.coord (powerFrame e d) h).injective
  change val _ h _ = val _ h _
  rw [localPower_val,Framing.val_change (powerFrame e d) (powerFrame f d) h k,
    localPower_val,power_coeff,Framing.val_change e f h k,mul_pow]

/-- In every frame the coefficient of the power section is the power
    of the original coefficient. -/
def IsPower (s : sec L.sheaf ⊤) (d : ℕ) (t : sec (Line.power L d).sheaf ⊤) : Prop :=
  ∀ (U : Opens X) (e : Frame L.sheaf U) (x : X), x ∈ U →
    components (fun _ : Fin 1 => t) (powerFrame e d) x 0 =
      components (fun _ : Fin 1 => s) e x 0 ^ d

theorem power_section (s : sec L.sheaf ⊤) (d : ℕ) :
    ∃ t : sec (Line.power L d).sheaf ⊤, IsPower s d t := by
  choose W hw fr using fun x : X => slice_frame L.rank x
  let a := fun x => Classical.choice (fr x)
  have cov : ⊤ ≤ iSup W := fun x _ => Opens.mem_iSup.mpr ⟨x,hw x⟩
  let R := Modules.ring AX.object.space.toRingedSpace
  have glued : ∃ t : sec (Line.power L d).sheaf ⊤, ∀ x,
      resM le_top t = localPower s (a x) d := by
    refine (TopCat.Sheaf.existsUnique_gluing'
      ((SheafOfModules.toSheaf.{0} R).obj (Line.power L d).sheaf)
      W ⊤ (fun _ => homOfLE le_top) cov (fun x => localPower s (a x) d)
      ?_).exists
    intro x y
    exact localPower_agree s (a x) (a y) d inf_le_left inf_le_right
  obtain ⟨t,ht⟩ := glued
  refine ⟨t,fun V e x hx => ?_⟩
  let z : ↥(V ⊓ W x) := ⟨x,hx,hw x⟩
  have he : resM (M := (Line.power L d).sheaf) (le_top : V ⊓ W x ≤ ⊤) t =
      resM inf_le_left (localPower s e d) := by
    rw [localPower_agree s e (a x) d inf_le_left inf_le_right,← ht,Descent.res_comp]
  rw [components_val _ _ inf_le_left z 0,components_val _ _ inf_le_left z 0,
    he]
  exact (congrArg (AX.object.value z) (localPower_val s e d (inf_le_left : V ⊓ W x ≤ V))).trans
    (map_pow _ _ _)

theorem IsPower.nonzero {s : sec L.sheaf ⊤} {d : ℕ} {t : sec (Line.power L d).sheaf ⊤}
    (h : IsPower s d t) (hn : ev L s x ≠ 0) : ev (Line.power L d) t x ≠ 0 := by
  obtain ⟨U,hx,⟨e⟩⟩ := slice_frame L.rank x
  apply (ev_ne t (powerFrame e d) hx).mpr
  rw [h U e x hx]
  exact pow_ne_zero _ ((ev_ne s e hx).mp hn)

end
end KT3.CI.DP

#print axioms KT3.CI.DP.power_coeff
#print axioms KT3.CI.DP.power_ratio
#print axioms KT3.CI.DP.localPower_val
#print axioms KT3.CI.DP.localPower_agree
#print axioms KT3.CI.DP.power_section
#print axioms KT3.CI.DP.IsPower.nonzero
