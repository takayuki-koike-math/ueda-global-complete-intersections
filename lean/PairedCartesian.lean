module

public import NormalReflection
public import PurePositiveAtlas

/-! # The paired real coordinates split off the first complex coordinate -/

@[expose] public section
noncomputable section
open Function
open scoped ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace ANNS.BoxFormStokes.Polar
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open Atlas.Pure
variable {d : ℕ}

theorem baseVolume_apply {n : ℕ} (h : d*2 = n) (w : Fin n → ℝ) :
    (baseVolume d n h).val w = Atlas.Paired.join d (w ∘ finCongr h) := by
  subst n
  rfl

theorem paired_join (w : Model (2*d+1)) :
    (pairedCoords d).symm w = Atlas.Paired.join (d+1) (w ∘ (finCongr (pairedSize d)).symm) := by
  let R : Model (2*d+1) →ₗ[ℝ] H (d+1) := {
    toFun z := Atlas.Paired.join (d+1) (z ∘ (finCongr (pairedSize d)).symm)
    map_add' := fun x y => map_add (Atlas.Paired.join (d+1))
      (x ∘ (finCongr (pairedSize d)).symm) (y ∘ (finCongr (pairedSize d)).symm)
    map_smul' := fun a x => map_smul (Atlas.Paired.join (d+1)) a
      (x ∘ (finCongr (pairedSize d)).symm) }
  have he : (pairedCoords d).symm.toLinearEquiv.toLinearMap = R := by
    apply (Pi.basisFun ℝ _).ext
    intro j
    rw [Pi.basisFun_apply]
    change (pairedCoords d).symm (Pi.single j 1) =
      Atlas.Paired.join (d+1) ((Pi.single j (1:ℝ)) ∘ (finCongr (pairedSize d)).symm)
    rw [pairedCoords_symm,ANNS.ChapterIII.Bidegree.Frame.paired,Pi.basisFun_apply]
    congr 1
    funext k
    simp [Pi.single_apply,Fin.ext_iff]
  exact DFunLike.congr_fun he w

theorem cartesian_paired (v : H (d+1)) :
    cartesian d (pairedCoords d v) = (Fin.tail v,v 0) := by
  obtain ⟨w,rfl⟩ := (pairedCoords d).symm.surjective v
  rw [ContinuousLinearEquiv.apply_symm_apply,paired_join]
  apply Prod.ext
  · funext i
    change baseLinear d (Fin.tail (Fin.tail w)) i =
      Atlas.Paired.join (d+1) (w ∘ (finCongr (pairedSize d)).symm) i.succ
    rw [baseLinear,baseVolume_apply,Atlas.Paired.join_apply,Atlas.Paired.join_apply]
    have eq (k : Fin 2) :
        (finCongr (Nat.mul_comm d 2) (Atlas.Paired.index i k)).succ.succ =
          (finCongr (pairedSize d)).symm (Atlas.Paired.index i.succ k) := by
      apply Fin.ext
      simp only [Fin.val_succ,finCongr_apply,Fin.val_cast,finCongr_symm,Atlas.Paired.index_val]
      omega
    simp only [comp_apply,Fin.tail,eq]
  · rw [cartesian_apply,Atlas.Paired.join_apply]
    rfl

end ANNS.BoxFormStokes.Polar

#print axioms ANNS.BoxFormStokes.Polar.paired_join
#print axioms ANNS.BoxFormStokes.Polar.cartesian_paired
