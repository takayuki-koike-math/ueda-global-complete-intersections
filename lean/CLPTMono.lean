import CLPTMonoMap
import CLPTRootFrame

/-! # Injectivity and image of the inclusion into the pole sheaf -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry KT3.IdealSequence
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {F : Modules.Mod AX.object.space.toRingedSpace} {U T : Opens X}

theorem inclusion_image (hI : Modules.FiniteLocallyFree (sheaf i))
    (e : Frame F U) (b : Frame (sheaf i) U) (d : ℕ) (h : T ≤ U)
    (s : sec (PoleTensor.twist F (sheaf i) d) T) :
    (∃ z, (inclusion hI F d).val.app (op T) z = s) ↔
      resR (X := AX.object.space.toRingedSpace) h (eqn b) ^ (d+1) ∣
        val (PoleTensor.frame hI e b d) h s := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,inclusion_val hI e b d h z⟩
  rintro ⟨a,ha⟩
  refine ⟨vec (kFrame hI e b) h a,?_⟩
  apply (Framing.coord (PoleTensor.frame hI e b d) h).injective
  exact (inclusion_val hI e b d h _).trans ((congrArg (_ * ·) (val_vec _ _ a)).trans ha.symm)

theorem equation_regular (b : Frame (sheaf i) U) (h : T ≤ U) :
    Function.Injective (fun r : R AX.object.space.toRingedSpace T =>
      resR (X := AX.object.space.toRingedSpace) h (eqn b) * r) := by
  intro r s he
  have hv : vec b h r = vec b h s := by
    apply Subtype.ext
    rw [eqn_multiple b h,eqn_multiple b h,val_vec,val_vec,mul_comm r,mul_comm s]
    exact he
  exact (val_vec b h r).symm.trans ((congrArg (val b h) hv).trans (val_vec b h s))

theorem equation_regular_pow (b : Frame (sheaf i) U) (h : T ≤ U) (d : ℕ) :
    Function.Injective (fun r : R AX.object.space.toRingedSpace T =>
      resR (X := AX.object.space.toRingedSpace) h (eqn b) ^ d * r) := by
  induction d with
  | zero => intro r s he; simpa only [pow_zero,one_mul] using he
  | succ d ih =>
    intro r s he
    apply ih
    apply equation_regular b h
    dsimp only at he
    rw [pow_succ',mul_assoc,mul_assoc] at he
    exact he

theorem inclusion_inj_on (hI : Modules.FiniteLocallyFree (sheaf i))
    (e : Frame F U) (b : Frame (sheaf i) U) (d : ℕ) (h : T ≤ U) :
    Function.Injective ((inclusion hI F d).val.app (op T)) := by
  intro u v he
  apply (Framing.coord (kFrame hI e b) h).injective
  exact equation_regular_pow b h (d+1) ((inclusion_val hI e b d h u).symm.trans
    ((congrArg (val (PoleTensor.frame hI e b d) h) he).trans (inclusion_val hI e b d h v)))

theorem joint_frames (hI : Modules.Invertible (sheaf i))
    (hF : Modules.Invertible F) (x : X) :
    ∃ (G : Opens X) (_e : Frame F G) (_b : Frame (sheaf i) G), x ∈ G := by
  obtain ⟨V,hv,⟨a⟩⟩ := slice_frame hF x
  obtain ⟨W,hw,⟨c⟩⟩ := slice_frame hI x
  obtain ⟨e,_⟩ := frame_of_unit a (W := V ⊓ W) inf_le_left (l := fun _ => 1)
    (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero)
  obtain ⟨b,_⟩ := frame_of_unit c (W := V ⊓ W) inf_le_right (l := fun _ => 1)
    (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero)
  exact ⟨V ⊓ W,e,b,hv,hw⟩

theorem inclusion_injective (hI : Modules.Invertible (sheaf i)) (hF : Modules.Invertible F)
    (d : ℕ) (T : Opens X) : Function.Injective ((inclusion hI.finite F d).val.app (op T)) := by
  intro s t he
  choose G e b hg using joint_frames hI hF
  have hG : T ≤ iSup G := fun x _ => Opens.mem_iSup.mpr ⟨x,hg x⟩
  apply InternalHom.separated hG
  intro x
  apply inclusion_inj_on hI.finite (e x) (b x) d inf_le_right
  let f := (inclusion hI.finite F d).val
  let k : T ⊓ G x ≤ T := inf_le_left
  exact (PresheafOfModules.naturality_apply f (homOfLE k).op s).trans
    ((congrArg (resM k) he).trans (PresheafOfModules.naturality_apply f (homOfLE k).op t).symm)

theorem inclusion_mono (hI : Modules.Invertible (sheaf i)) (hF : Modules.Invertible F)
    (d : ℕ) : Mono (inclusion hI.finite F d) := by
  constructor
  intro Z f g he
  ext U s
  exact inclusion_injective hI hF d U.unop
    (congrArg (fun u : Z ⟶ PoleTensor.twist F (sheaf i) d => u.val.app U s) he)

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.inclusion_image
#print axioms KT3.CI.CLPT.equation_regular
#print axioms KT3.CI.CLPT.equation_regular_pow
#print axioms KT3.CI.CLPT.inclusion_inj_on
#print axioms KT3.CI.CLPT.joint_frames
#print axioms KT3.CI.CLPT.inclusion_injective
#print axioms KT3.CI.CLPT.inclusion_mono
