import LinearFrameRestriction

/-! # Gluing rank-one frames over an arbitrary open -/
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame RankDescent
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

private theorem glue_aux {X : RingedSpace.{0}} {M : Modules.Mod X} {J : Type}
    {U : J → Opens X} {W : Opens X}
    (sub : ∀ j, U j ≤ W) (cov : ∀ x ∈ W, ∃ j, x ∈ U j)
    (a : ∀ j, Frame M (U j))
    (he : ∀ j k, coeff (a j) (a k) (T := U j ⊓ U k) inf_le_left inf_le_right = 1) :
    ∃ b : Frame M W, ∀ j, coeff (a j) b le_rfl (sub j) = 1 := by
  have cover (T : Opens X) (h : T ≤ W) : T ≤ ⨆ j, T ⊓ U j := by
    intro x hx
    obtain ⟨j,hj⟩ := cov x (h hx)
    exact Opens.mem_iSup.mpr ⟨j,hx,hj⟩
  have vs (j k : J) {T : Opens X} (hj : T ≤ U j) (hk : T ≤ U k) (x : R X T) :
      vec (a j) hj x = vec (a k) hk x := by
    have e := FlatIdeal.narrow (a j) (a k) inf_le_left inf_le_right (le_inf hj hk)
    rw [he,map_one] at e
    have e' : vec (a j) hj 1 = vec (a k) hk 1 := by
      exact (congrArg (vec (a j) hj) e.symm).trans (vec_val _ _ _)
    simpa only [← map_smul,smul_eq_mul,mul_one] using
      congrArg (fun y : sec M T => x • y) e'
  have cs (j k : J) {T : Opens X} (hj : T ≤ U j) (hk : T ≤ U k) (x : sec M T) :
      val (a j) hj x = val (a k) hk x := by
    apply (Framing.coord (a j) hj).symm.injective
    change vec _ _ _ = vec _ _ _
    rw [vec_val,vs j k hj hk,vec_val]
  have coord (T : Opens X) (h : T ≤ W) (x : sec M T) :
      ∃ y : R X T, ∀ j, resR (inf_le_left : T ⊓ U j ≤ T) y =
        val (a j) inf_le_right (resM inf_le_left x) := by
    refine (X.sheaf.existsUnique_gluing' (fun j => T ⊓ U j) T (fun _ => homOfLE inf_le_left)
      (cover T h) (fun j => val (a j) inf_le_right (resM inf_le_left x)) ?_).exists
    intro j k
    change resR inf_le_left (val (a j) inf_le_right (resM inf_le_left x)) =
      resR inf_le_right (val (a k) inf_le_right (resM inf_le_left x))
    rw [← val_res,← val_res,res_comp,res_comp]
    exact cs _ _ _ _ _
  have gen (T : Opens X) (h : T ≤ W) (x : R X T) :
      ∃ y : sec M T, ∀ j, resM (inf_le_left : T ⊓ U j ≤ T) y =
        vec (a j) inf_le_right (resR inf_le_left x) := by
    refine (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{0} (Modules.ring X)).obj M)
      (fun j => T ⊓ U j) T (fun _ => homOfLE inf_le_left) (cover T h)
      (fun j => vec (a j) inf_le_right (resR inf_le_left x)) ?_).exists
    intro j k
    change resM inf_le_left (vec (a j) inf_le_right (resR inf_le_left x)) =
      resM inf_le_right (vec (a k) inf_le_right (resR inf_le_left x))
    rw [← vec_res,← vec_res,Descent.Atlas.compR,Descent.Atlas.compR]
    exact vs _ _ _ _ _
  choose C hc using coord
  choose G hg using gen
  have extR (T : Opens X) (h : T ≤ W) (x y : R X T)
      (e : ∀ j, resR (inf_le_left : T ⊓ U j ≤ T) x = resR inf_le_left y) : x = y :=
    X.sheaf.eq_of_locally_eq' _ T (fun _ => homOfLE inf_le_left) (cover T h) x y e
  let E (T : Opens X) (h : T ≤ W) : sec M T ≃ₗ[R X T] R X T := {
    toFun := C T h
    invFun := G T h
    left_inv := by
      intro x
      refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{0} (Modules.ring X)).obj M)
        (fun j => T ⊓ U j) T (fun _ => homOfLE inf_le_left) (cover T h) _ _ ?_
      intro j
      change resM (inf_le_left : T ⊓ U j ≤ T) (G T h (C T h x)) = resM inf_le_left x
      rw [hg,hc,vec_val]
    right_inv := by
      intro x
      apply extR T h
      intro j
      rw [hc,hg,val_vec]
    map_add' := by
      intro x y
      apply extR T h
      intro j
      rw [map_add,hc,hc,hc,res_add,map_add]
    map_smul' := by
      intro x y
      apply extR T h
      intro j
      change _ = resR inf_le_left (x * C T h y)
      rw [map_mul,hc,hc,res_smul,map_smul,smul_eq_mul] }
  let b : Triv M W 1 := {
    coord := fun {T} h => (E T h).trans (RankDescent.singleton T).symm
    res := by
      intro T D h k x l
      change C D (k.trans h) (resM k x) = resR k (C T h x)
      apply extR D (k.trans h)
      intro j
      have e := congrArg (resR (inf_le_inf k (le_refl (U j)))) (hc T h x j)
      rw [Descent.Atlas.compR,← val_res,res_comp] at e
      rw [hc,res_comp,Descent.Atlas.compR]
      exact e.symm }
  refine ⟨b.lineFrame,?_⟩
  intro j
  change val (a j) le_rfl (G (U j) (sub j) 1) = 1
  have e := congrArg (resM (le_inf (le_refl (U j)) (le_refl (U j)))) (hg (U j) (sub j) 1 j)
  rw [res_comp,← vec_res,map_one,map_one] at e
  have hr (x : sec M (U j)) : resM le_rfl x = x := by
    change M.val.map (𝟙 (op (U j))) x = x
    rw [M.val.map_id]
    rfl
  rw [hr] at e
  rw [e,val_vec]

theorem glue_frames {X : TopCat.{0}} {AX : Atlas X}
    {M : Modules.Mod AX.object.space.toRingedSpace} {J : Type}
    {U : J → Opens X} {W : Opens X}
    (sub : ∀ j, U j ≤ W) (cov : ∀ x ∈ W, ∃ j, x ∈ U j)
    (a : ∀ j, Frame M (U j))
    (he : ∀ j k, coeff (a j) (a k) (T := U j ⊓ U k) inf_le_left inf_le_right = 1) :
    ∃ b : Frame M W, ∀ j, coeff (a j) b le_rfl (sub j) = 1 :=
  glue_aux sub cov a he

end
end KT3.CI
#print axioms KT3.CI.glue_frames
