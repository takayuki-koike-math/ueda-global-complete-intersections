module

public import TopSlot
public import ANNS.ChapterIII.ZeroDbarForms
public import ANNS.ChapterIII.PullDolbeault

/-! # Pullback of the free antiholomorphic factors and replacement of the holomorphic top form -/

@[expose] public section
noncomputable section
open TopologicalSpace
open scoped Classical TensorProduct
namespace ANNS.ChapterIII.Bidegree.WithFrame.TopSlot
open ComplexTangent Positivity Connection TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 800000
set_option maxRecDepth 5400

variable {n m p q : ℕ} {U : Opens (H n)} {V : Opens (H m)}

theorem dz_closed (U : Opens (H n)) : onForms U .anti (dz U) = 0 := by
  apply (zero_iff_coeff (dz_degree U)).mpr
  intro J x hx
  rw [FiberHodge.full_unique J,dz,readCoeff_basic,ite_eq_left ⟨rfl,rfl⟩]
  exact (analyticAt_const (v := (1 : ℂ))).congr
    ((U.isOpen.eventually_mem hx).mono fun _ h => (one_value h).symm)

theorem unpack_dbar {v : Local U} (hv : v ∈ degree U n q) :
    unpack (q+1) (onForms U .anti v) = onForms U .anti (unpack q v) := by
  have he : onForms U .anti v = onForms U .anti (unpack q v) * dz U := by
    have h := partial_wedge .anti (unpack_type (q := q) v) (dz U)
    rw [pack_unpack hv,dz_closed,mul_zero,smul_zero,add_zero] at h
    exact h
  rw [he]
  apply unpack_pack
  exact anti_shift _ (unpack_type v)

def lead (v : Local U) := readCoeff (fullIndex n) (emptyIndex n) v

theorem factor_zero {v : Local U} (hv : v ∈ degree U n 0) :
    scalar U (lead v) * dz U = v := by
  refine form_induction (p := n) (q := 0) (fun v : Local U => scalar U (lead v) * dz U = v)
    ?_ ?_ ?_ ?_ hv
  · intro a j k
    rw [FiberHodge.full_unique j,empty_unique k,lead,readCoeff_basic,ite_eq_left ⟨rfl,rfl⟩,
      scalar_eq,dz,wedge_simple,mul_one,one_mul]
  · rw [lead,map_zero,map_zero,zero_mul]
  · intro u v hu hv
    unfold lead at *
    rw [map_add,map_add,add_mul,hu,hv]
  · intro c v h
    unfold lead at *
    rw [map_smul,map_smul,smul_mul_assoc,h]

variable {F : H n → H m} (f : Substitution F U V) (η : Local U)

def send (q : ℕ) : Local V →ₗ[ℂ] Local U where
  toFun z := pull f (unpack q z) * η
  map_add' v w := by rw [map_add,map_add,add_mul]
  map_smul' a v := by rw [map_smul,map_smul,smul_mul_assoc,RingHom.id_apply]

theorem send_degree {η : Local U} (h : η ∈ degree U p 0) (v : Local V) :
    send f η q v ∈ degree U p q := by
  change f.pullForm (unpack q v) * η ∈ _
  simpa only [Nat.zero_add,Nat.add_zero] using
    wedge_degree (f.pullForm_type (unpack_type (q := q) v)) h

theorem send_dbar (h : onForms U .anti η = 0) {v : Local V} (hv : v ∈ degree V m q) :
    send f η (q+1) (onForms V .anti v) = onForms U .anti (send f η q v) := by
  change f.pullForm (unpack (q+1) _) * η = onForms U .anti (f.pullForm (unpack q v) * η)
  rw [unpack_dbar hv,partial_wedge .anti (f.pullForm_type (unpack_type v)),h,
    mul_zero,smul_zero,add_zero,f.formula_125]

theorem send_zero {v : Local V} (hv : v ∈ degree V m 0) :
    send f η 0 v = scalar U (f.scalarMap (lead v)) * η := by
  have h : unpack 0 v = scalar V (lead v) := by
    exact (congrArg (unpack 0) (factor_zero hv).symm).trans (unpack_pack (scalar_degree _))
  change f.pullForm (unpack 0 v) * η = _
  rw [h,scalar_eq,f.pullForm_scalar,scalar_eq]

theorem send_wedge {β v : Local V} (hb : β ∈ degree V 0 q) (hv : v ∈ degree V m 0) :
    send f η q (β * v) = pull f β * send f η 0 v := by
  have he : unpack q (β * v) = β * scalar V (lead v) := by
    have hd : β * scalar V (lead v) ∈ degree V 0 q :=
      wedge_degree hb (scalar_degree _)
    rw [← unpack_pack hd,mul_assoc β _ (dz V),factor_zero hv]
  change pull f (unpack q (β * v)) * η = _
  rw [he,map_mul,mul_assoc,send_zero f η hv]
  exact congrArg (fun r => pull f β * (r * η)) (f.pullForm_scalar _)

end ANNS.ChapterIII.Bidegree.WithFrame.TopSlot
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_dbar
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_zero
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_wedge
