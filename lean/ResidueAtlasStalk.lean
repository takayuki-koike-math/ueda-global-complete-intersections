import ResidueAtlas
import LineStalkCoordinates

/-! # Local exactness of the residue in any stalk frame

Sections that vanish after restriction annihilate the direct image. Conversely,
in matching frames the residue of a section vanishes precisely where its
coefficient restricts to zero. This characterizes the kernel in any linear
coordinate without a choice of local equation or an inclusion morphism.
-/

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual
open Descent Descent.Frame Descent.Twist.LocalCoordinates
open TensorStalk (pointMap pointMap_germ)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5900
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000

namespace KT3.ResidueStalks
noncomputable section
namespace ScalarRestriction

variable {X Y : RingedSpace.{0}} {f : Y ⟶ X} {M : Modules.Mod X} {N : Modules.Mod Y}
  {U T : Opens X} {x : X}

/-- A germ restricting to zero kills every stalk of a direct image. -/
theorem annihilate (ht : x ∈ T) (r : R X T) (hr : scalar f T r = 0)
    (v : stalk ((Modules.direct f).obj N) x) :
    germR ht r • v = 0 := by
  obtain ⟨W,k,hw,a,rfl⟩ := rep ht v
  rw [← germR_res k r hw,← germ_smul]
  have he : resR k r • a = 0 := by
    change scalar f W (resR k r) • (show sec N (pre f W) from a) = 0
    rw [← res_scalar,hr,map_zero,zero_smul]
  rw [he,map_zero]

theorem frame_decompose (b : Frame M U) (h : T ≤ U) (a : sec M T) :
    val b h a • vec b h 1 = a := by
  rw [← map_smul,smul_eq_mul,mul_one,vec_val]

namespace Matching
variable (D : Matching f M N)

theorem local_onto (lift : ∀ (T : Opens X) (s : R Y (pre f T)) (x : X), x ∈ T →
    ∃ (W : Opens X) (k : W ≤ T), x ∈ W ∧ ∃ r, scalar f W r = resR (mono f k) s)
    (x : X) : Function.Surjective (pointMap x D.residue) := by
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup D.U by rw [D.cover]; trivial)
  intro z
  obtain ⟨T,h,ht,a,rfl⟩ := rep hj z
  let b : sec N (pre f T) := a
  obtain ⟨W,k,hw,r,hr⟩ := lift T (val (D.along j) (mono f h) b) x ht
  refine ⟨germ M hw (vec (D.simple j) (k.trans h) r), ?_⟩
  rw [pointMap_germ, D.residue_local j (k.trans h),val_vec,hr,← val_res,vec_val]
  exact germ_res k a hw

theorem ker_coordinate (x : X) (b : LineStalk.Frame M x)
    (J : Ideal (X.presheaf.stalk x))
    (mem : ∀ z, z ∈ J ↔ ∃ (T : Opens X) (ht : x ∈ T) (r : R X T),
      scalar f T r = 0 ∧ germR ht r = z)
    (z : stalk M x) : pointMap x D.residue z = 0 ↔ b z ∈ J := by
  constructor
  · obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup D.U by rw [D.cover]; trivial)
    obtain ⟨T,h,ht,a,rfl⟩ := rep hj z
    intro hz
    let L := (Modules.direct f).obj N
    have he : germ L ht (D.residue.val.app (op T) a) = germ L ht 0 :=
      (pointMap_germ D.residue ht a).symm.trans (hz.trans (map_zero _).symm)
    obtain ⟨W,hw,k,l,zero⟩ := TopCat.Presheaf.germ_eq (X := X.carrier) L.val.presheaf x
      ht ht (D.residue.val.app (op T) a) 0 he
    change resM k.le (D.residue.val.app (op T) a) = resM l.le (0 : sec L T) at zero
    have hz' : resM l.le (0 : sec L T) = 0 := map_zero _
    rw [hz',D.residue_res j (k.le.trans h)] at zero
    let r := val (D.simple j) (k.le.trans h) (resM k.le a)
    have hr : scalar f W r = 0 :=
      (val_vec (D.along j) (mono f (k.le.trans h)) _).symm.trans
        ((congrArg (val (D.along j) (mono f (k.le.trans h))) zero).trans (map_zero _))
    have hin : germR hw r ∈ J := (mem _).mpr ⟨W,hw,r,hr,rfl⟩
    rw [← germ_res k.le a hw,← frame_decompose (D.simple j) (k.le.trans h) (resM k.le a),
      germ_smul,map_smul,smul_eq_mul]
    exact J.mul_mem_right _ hin
  · intro hz
    obtain ⟨T,ht,r,hr,he⟩ := (mem _).mp hz
    have h : germR ht r • b.symm 1 = z := by
      apply b.injective
      rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one,he]
    rw [← h,map_smul]
    exact annihilate ht r hr _

end Matching
end ScalarRestriction

namespace ResidueAtlas

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
  {d : ℕ} {bx : AX.Pure (d+1)} {by' : A.Pure d} {i : A.object ⟶ AX.object}
  (D : ResidueAtlas i bx by')

theorem surjective (hi : ClosedEmbedding.Presentation i) (x : X) :
    Function.Surjective (atGerm (AX := AX) D.residue x) :=
  D.local_onto hi.lifts x

theorem ker_iff (x : X)
    (b : LineStalk.Frame (X := AX.object.space.toRingedSpace) (pole i bx) x)
    (z : stalk (X := AX.object.space.toRingedSpace) (pole i bx) x) :
    atGerm (AX := AX) D.residue x z = 0 ↔ b z ∈ (defining i).atPoint x := by
  refine D.ker_coordinate x b ((defining i).atPoint x) ?_ z
  intro w
  rw [(defining i).mem_atPoint]
  constructor
  · rintro ⟨T,ht,r,hr,he⟩
    exact ⟨T,ht,r,(IdealSequence.mem i T r).mp hr,he⟩
  · rintro ⟨T,ht,r,hr,he⟩
    exact ⟨T,ht,r,(IdealSequence.mem i T r).mpr hr,he⟩

end ResidueAtlas
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.ResidueAtlas.surjective
#print axioms KT3.ResidueStalks.ResidueAtlas.ker_iff