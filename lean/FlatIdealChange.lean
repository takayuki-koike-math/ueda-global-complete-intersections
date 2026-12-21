import NormalPicardFrame

/-! # Prescribing a frame change by a unit over a subopen -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed AlgebraicGeometry
open Descent Descent.Frame RankDescent
namespace KT3.FlatIdeal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

universe u
variable {X : RingedSpace.{u}} {M : Modules.Mod X} {U V T D : Opens X}

theorem prescribed (e : Frame M U) (h : V ≤ U) (s : (R X V)ˣ) :
    ∃ g : Frame M V, coeff e g h le_rfl = s.val := by
  let d : ∀ {T : Opens X}, T ≤ V → (R X T ≃ₗ[R X T] R X T) :=
    fun {_} k => {
      toFun := fun a => resR k (s⁻¹).val * a
      invFun := fun a => resR k s.val * a
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun _ _ => mul_left_comm _ _ _
      left_inv := fun a => by dsimp only; rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul]
      right_inv := fun a => by dsimp only; rw [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul] }
  let b : Triv M V 1 := {
    coord := fun {T} k => ((Framing.coord e (k.trans h)).trans (d k)).trans (RankDescent.singleton T).symm
    res := by
      intro T D k l a j
      change resR (l.trans k) (s⁻¹).val * val e (l.trans (k.trans h)) (resM l a) =
        resR l (resR k (s⁻¹).val * val e (k.trans h) a)
      rw [map_mul,Descent.Atlas.compR,val_res] }
  refine ⟨b.lineFrame,?_⟩
  change val e h (vec e h (resR (le_refl V) s.val * 1)) = _
  rw [val_vec,Descent.Atlas.idR,mul_one]

theorem narrow (e : Frame M U) (f : Frame M V) (h : T ≤ U) (k : T ≤ V) (l : D ≤ T) :
    coeff e f (l.trans h) (l.trans k) = resR l (coeff e f h k) := by
  rw [coeff,coeff,← val_res,← vec_res,map_one (resR l)]

theorem same (e : Frame M U) (f : Frame M V) (g : Frame M T)
    (h : T ≤ U) (k : T ≤ V) (he : coeff e g h le_rfl = coeff e f h k) :
    coeff g f le_rfl k = 1 := by
  rw [← coeff_mul g e f le_rfl h k,← he,coeff_inv]

theorem matched (e : Frame M U) (f : Frame M V) (g : Frame M T) (b : Frame M D)
    (h : T ≤ U) (k : D ≤ V) (he : coeff g e le_rfl h = 1) (hf : coeff b f le_rfl k = 1)
    {S : Opens X} (m : S ≤ T) (n : S ≤ D) :
    coeff g b m n = coeff e f (m.trans h) (n.trans k) := by
  have a : coeff g e m (m.trans h) = 1 := by
    rw [narrow g e le_rfl h m,he,map_one]
  have c : coeff b f n (n.trans k) = 1 := by
    rw [narrow b f le_rfl k n,hf,map_one]
  rw [← one_mul (coeff e f _ _),← a,coeff_mul,← coeff_mul g b f m n (n.trans k),c,mul_one]

end
end KT3.FlatIdeal
#print axioms KT3.FlatIdeal.prescribed
#print axioms KT3.FlatIdeal.narrow
#print axioms KT3.FlatIdeal.same
#print axioms KT3.FlatIdeal.matched
