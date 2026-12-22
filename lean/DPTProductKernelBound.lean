import DPTProductKernelAlong
import DPHilbertVanishing

/-! # §2.1. The kernel of restriction to a divisor is controlled by the ideal twist -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding AnalyticGeometry
open scoped Topology Classical TensorProduct
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open CurveIndex
variable {T : Stage}

open KT3.CI.DP.Hilbert.Graded
open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence
variable {S : Stage} {m n k : ℕ}

namespace Graded

theorem vanishing_implies_kernel (i : S.A.object ⟶ T.A.object)
    (u : Rk T k) (hu : u ∈ along T k i.val.base) :
    (Divisor.restrict i (T.M k)).val.app (op ⊤) (secOf T k u) = 0 := by
  apply InternalHom.separated (show (⊤ : Opens T.X) ≤ iSup (Graded.base T).family from
    (Graded.base T).total.ge)
  intro j
  let V := (⊤ : Opens T.X) ⊓ (Graded.base T).family j
  let a := frame (Graded.base T) k j
  have h : V ≤ ⊤ := inf_le_left
  have l : V ≤ (Graded.base T).family j := inf_le_right
  have hz : resM (M := Divisor.image i (T.M k)) h 0 = 0 := map_zero _
  rw [hz,CLPT.res_apply,Divisor.kernel_on a l]
  apply (vanishing_iff (A := Set.range i.val.base) (R := T.A.object) (U := V) _).mpr
  rintro ⟨z,hz'⟩ ⟨p,rfl⟩
  have h₀ := (encode_zero_iff u (i.val.base p)).mp ((mem_along T k _ u).mp hu p)
  exact (components_val (fun _ : Fin 1 => secOf T k u) a l ⟨_,hz'⟩ 0).symm.trans
    (h₀ _ a (l hz'))

def liftLinear (L : HolBundle.Object T.A 1) (f : L.sheaf ⟶ T.M k) :
    Global L →ₗ[ℂ] Rk T k where
  toFun u := (secOf T k).symm (f.val.app (op ⊤) ((L.data.fromSheaf ⊤).symm u))
  map_add' u v := by rw [map_add,map_add,map_add]
  map_smul' c u := by
    have he : (L.data.fromSheaf ⊤).symm (c • u) =
        T.A.object.scalar c • (L.data.fromSheaf ⊤).symm u := by
      obtain ⟨t,rfl⟩ := (L.data.fromSheaf ⊤).surjective u
      apply (L.data.fromSheaf ⊤).injective
      rw [AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply]
      rfl
    apply (secOf T k).injective
    rw [AddEquiv.apply_symm_apply,he,map_smul]
    change _ = secOf T k (c • _)
    rw [secOf_smul,AddEquiv.apply_symm_apply]

theorem along_bound [T2Space T.X] [CompactSpace T.X] (i : S.A.object ⟶ T.A.object)
    (hI : Modules.Invertible (sheaf i)) (k : ℕ) :
    Module.finrank ℂ ↥(along T k i.val.base) ≤
      h T.A 0 (lineClass (CLPT.K (T.M k) (sheaf i))
        (Framing.invertible_tensor (Line.power T.L k).rank hI)) := by
  have hK := Framing.invertible_tensor (Line.power T.L k).rank hI
  let L := Gluing.ofModule (A := T.A) hK
  let e : CLPT.K (T.M k) (sheaf i) ≅ L.sheaf := Gluing.sectionIso (A := T.A) hK
  have hl : lineClass (CLPT.K (T.M k) (sheaf i)) hK = Line.cl L :=
    (class_eq_iff hK L.rank).mpr ⟨e⟩
  let f := e.inv ≫ CLPT.base hI.finite (T.M k)
  have hle : along T k i.val.base ≤ LinearMap.range (liftLinear (T := T) L f) := by
    intro u hu
    obtain ⟨v,hv⟩ := Divisor.preimage hI (Line.power T.L k).rank (secOf T k u)
      (vanishing_implies_kernel (T := T) (S := S) i u hu)
    refine ⟨L.data.fromSheaf ⊤ (e.hom.val.app (op ⊤) v),?_⟩
    apply (secOf T k).injective
    change secOf T k ((secOf T k).symm (f.val.app (op ⊤) ((L.data.fromSheaf ⊤).symm
      (L.data.fromSheaf ⊤ (e.hom.val.app (op ⊤) v))))) = _
    rw [AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply]
    change (e.hom ≫ e.inv ≫ CLPT.base hI.finite (T.M k)).val.app (op ⊤) v = _
    rw [Iso.hom_inv_id_assoc]
    exact hv
  let _ := finite_global (Line.power T.L k)
  let _ := finite_global L
  rw [hl,h_global]
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)

end Graded

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Graded.vanishing_implies_kernel
#print axioms KT3.CI.DP.Hilbert.Graded.liftLinear
#print axioms KT3.CI.DP.Hilbert.Graded.along_bound
