import DPFlagRestriction

/-! # §5. The divisor sequence after tensoring by an arbitrary line bundle -/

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

namespace Divisor
open AnalyticGeometry KT3.IdealSequence CLPT
open CategoryTheory.Limits

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {M : Serre.Coefficients AX} {T : Opens X}

theorem restriction_zero (hI : Modules.Invertible (sheaf i)) (hM : Modules.Invertible M) :
    base hI.finite M ≫ restrict i M = 0 := by
  ext U s
  let T := U.unop
  let f := base hI.finite M
  let g := restrict i M
  choose G e b hg using joint_frames hI hM
  have cov : T ≤ iSup G := fun x _ => Opens.mem_iSup.mpr ⟨x,hg x⟩
  change g.val.app (op T) (f.val.app (op T) s) = 0
  apply InternalHom.separated cov
  intro x
  have h : T ⊓ G x ≤ T := inf_le_left
  have hz : resM (M := image i M) h 0 = 0 := map_zero _
  rw [hz,res_apply,res_apply]
  exact (kernel_iff hI (e x) (b x) inf_le_right _).mpr ⟨_,rfl⟩

theorem preimage (hI : Modules.Invertible (sheaf i)) (hM : Modules.Invertible M)
    (s : sec M T) (hz : (restrict i M).val.app (op T) s = 0) :
    ∃ t, (base hI.finite M).val.app (op T) t = s := by
  let f := base hI.finite M
  let g := restrict i M
  have : Mono f := inclusion_mono hI hM 0
  have ht : (cokernel.π f).val.app (op T) s = (cokernel.π f).val.app (op T) 0 := by
    choose G e b hg using joint_frames hI hM
    have cov : T ≤ iSup G := fun x _ => Opens.mem_iSup.mpr ⟨x,hg x⟩
    apply InternalHom.separated cov
    intro x
    have h : T ⊓ G x ≤ T := inf_le_left
    have he : g.val.app (op (T ⊓ G x)) (resM h s) = 0 :=
      (res_apply g h s).symm.trans ((congrArg (resM h) hz).trans (map_zero _))
    rw [res_apply,res_apply,quotient_test]
    rw [show resM (M := M) h 0 = 0 from map_zero _,sub_zero]
    exact (kernel_iff hI (e x) (b x) inf_le_right _).mp he
  have h := (quotient_test f s 0).mp ht
  rwa [sub_zero] at h

variable {B N : Serre.Coefficients AX}

theorem zero (hI : Modules.Invertible (sheaf i)) (hM : Modules.Invertible M)
    (e : B ≅ K M (sheaf i)) (u : image i M ≅ N) :
    (e.hom ≫ base hI.finite M) ≫ (restrict i M ≫ u.hom) = 0 := by
  rw [Category.assoc,← Category.assoc (base hI.finite M),restriction_zero hI hM,
    zero_comp,comp_zero]

/-- Replace the ideal twist and restricted sheaf by isomorphic coefficients. -/
theorem short (hi : ClosedEmbedding.Presentation i)
    (hI : Modules.Invertible (sheaf i)) (hM : Modules.Invertible M)
    (e : B ≅ K M (sheaf i)) (u : image i M ≅ N) :
    (ShortComplex.mk _ _ (zero hI hM e u)).ShortExact := by
  have hm : Mono (base hI.finite M) := inclusion_mono hI hM 0
  have hp : Epi (restrict i M) := epi hi hM
  apply ShortComplex.ShortExact.mk'
  · apply exact_of_sections (R := AX.object)
    intro T s hs
    have hz : (restrict i M).val.app (op T) s = 0 := by
      have he : (restrict i M ≫ u.hom ≫ u.inv).val.app (op T) s = 0 := by
        rw [← Category.assoc]
        exact (congrArg (u.inv.val.app (op T)) hs).trans (map_zero _)
      rwa [Iso.hom_inv_id,Category.comp_id] at he
    obtain ⟨z,hz'⟩ := preimage hI hM s hz
    refine ⟨e.inv.val.app (op T) z,?_⟩
    change (e.inv ≫ e.hom ≫ base hI.finite M).val.app (op T) z = s
    rwa [Iso.inv_hom_id_assoc]
  · exact inferInstanceAs (Mono (e.hom ≫ base hI.finite M))
  · exact inferInstanceAs (Epi (restrict i M ≫ u.hom))

end Divisor
end
end KT3.CI.DP

#print axioms KT3.CI.DP.Divisor.restriction_zero
#print axioms KT3.CI.DP.Divisor.preimage
#print axioms KT3.CI.DP.Divisor.zero
#print axioms KT3.CI.DP.Divisor.short
