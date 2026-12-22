import DPLowerSurj
import DPBertiniPoint

/-! # The degree-one restriction kernel for a fundamental divisor -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry KT3.IdealSequence

namespace Bertini
variable {S T : Stage} {d n : ℕ}

variable (C : Cut S T d)

abbrev cutMap :=
  (Divisor.restrict C.i T.L.sheaf).val.app (op ⊤)

theorem cut_kernel_generator [CompactSpace T.X] [ConnectedSpace T.X] :
    ∃ v : sec T.L.sheaf ⊤, ∀ u : sec T.L.sheaf ⊤, cutMap C u = 0 →
      ∃ z : ℂ, u = T.A.object.scalar z • v := by
  let := C.t2
  let := C.countable
  have hI := rank_one C.closed C.large C.small
  have he : Line.cl T.L = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  have hK := Framing.invertible_tensor T.L.rank hI
  have hz : lineClass _ (unit_invertible (InternalHom.space T.A.functions)) =
      lineClass (CLPT.K T.L.sheaf (sheaf C.i)) hK := by
    refine Eq.trans ?_ (Framing.remark_3_104_tensor T.L.rank hI).symm
    rw [unit_class]
    change 0 = Line.cl T.L + (show Pic (InternalHom.space T.A.functions) from lineClass (sheaf C.i) hI)
    rw [he,neg_add_cancel]
  obtain ⟨e⟩ := (class_eq_iff (unit_invertible _) hK).mp hz
  let f := e.hom ≫ CLPT.base hI.finite T.L.sheaf
  refine ⟨f.val.app (op ⊤) (1 : T.A.Ring ⊤),fun u hu => ?_⟩
  obtain ⟨w,hw⟩ := Divisor.preimage hI T.L.rank u hu
  let g : T.A.Ring ⊤ := e.inv.val.app (op ⊤) w
  obtain ⟨z,hz'⟩ := KT3.IdealSequence.scalar (A := T.A) g
  refine ⟨z,?_⟩
  have ef : f.val.app (op ⊤) g = u := by
    change (e.inv ≫ e.hom ≫ CLPT.base hI.finite T.L.sheaf).val.app (op ⊤) w = u
    rwa [Iso.inv_hom_id_assoc]
  rw [← ef,← hz',← map_smul]
  exact congrArg (f.val.app (op ⊤)) (mul_one (T.A.object.scalar z)).symm

theorem cut_restricts_zero : cutMap C C.definingSection = 0 := by
  choose U hu ha using fun x => slice_frame T.L.rank x
  have cov : (⊤ : Opens T.X) ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x,hu x⟩
  apply InternalHom.separated cov
  intro x
  let V := (⊤ : Opens T.X) ⊓ U x
  let a := (ha x).some
  let h : V ≤ ⊤ := inf_le_left
  let k : V ≤ U x := inf_le_right
  have hz : resM (M := Divisor.image C.i T.L.sheaf) h 0 = 0 := map_zero _
  rw [hz,cutMap,CLPT.res_apply,Divisor.kernel_on a k]
  apply (vanishing_iff (A := Set.range C.i.val.base) (R := T.A.object) (U := V) _).mpr
  rintro ⟨z,hz'⟩ ⟨p,rfl⟩
  exact (components_val (fun _ : Fin 1 => C.definingSection) a k ⟨_,hz'⟩ 0).symm.trans
    (congrFun (C.simple.at_frame p a (k hz')).1 0)

theorem cut_kernel [CompactSpace T.X] [ConnectedSpace T.X]
    {t : sec T.L.sheaf ⊤} (ht : t ≠ 0) (h : cutMap C t = 0) :
    ∃ z : ℂ, C.definingSection = T.A.object.scalar z • t := by
  obtain ⟨v,hv⟩ := cut_kernel_generator C
  obtain ⟨a,ha⟩ := hv t h
  obtain ⟨b,hb⟩ := hv _ (cut_restricts_zero C)
  have han : a ≠ 0 := by
    intro e
    rw [e,map_zero,zero_smul] at ha
    exact ht ha
  exact ⟨b / a,by rw [ha,smul_smul,← map_mul,div_mul_cancel₀ _ han,hb]⟩

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.cut_kernel_generator
#print axioms KT3.CI.DP.Down.Bertini.cut_restricts_zero
#print axioms KT3.CI.DP.Down.Bertini.cut_kernel
