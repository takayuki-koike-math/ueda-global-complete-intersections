module

public import TopSlotPull

/-! # The sign when the holomorphic factor is written first

Moving the antiholomorphic factor to the left contributes the sign
of its interchange with the source holomorphic degree. Moving the
pulled-back factor to the right contributes the target sign.
-/

@[expose] public section
noncomputable section
open TopologicalSpace
namespace ANNS.ChapterIII.Bidegree.WithFrame.TopSlot
open ComplexTangent Connection
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
set_option maxRecDepth 5400

variable {n m p q k : ℕ} {U : Opens (H n)} {V : Opens (H m)}
    {F : H n → H m} (f : Substitution F U V) {η : Local U}

theorem send_dz (η : Local U) : send f η 0 (dz V) = η := by
  have h1 : (1 : Local V) ∈ degree V 0 0 := by
    simpa only [map_one] using scalar_degree (1 : Scalar V)
  have he := unpack_pack h1
  rw [one_mul] at he
  change pull f (unpack 0 (dz V)) * η = η
  rw [he,map_one,one_mul]

theorem send_hol_first {v β : Local V} (hη : η ∈ degree U p 0)
    (hv : v ∈ degree V m 0) (hb : β ∈ degree V 0 q) :
    send f η q (v * β) = (-1 : ℂ)^((m+p)*q) • (send f η 0 v * pull f β) := by
  have ht : pull f β ∈ degree U 0 q := f.pullForm_type hb
  rw [wedge_comm hv hb,map_smul,send_wedge f η hb hv,
    wedge_comm ht (send_degree f hη (q := 0) v),smul_smul]
  simp only [Nat.zero_add,Nat.add_zero,Nat.mul_comm q m,← pow_add,← Nat.add_mul]

/-- The relative sign for a drop of k in the holomorphic degree. -/
theorem send_hol_drop {v β : Local V} (hη : η ∈ degree U p 0)
    (hv : v ∈ degree V m 0) (hb : β ∈ degree V 0 q) (h : m = p+k) :
    send f η q (v * β) = (-1 : ℂ)^(k*q) • (send f η 0 v * pull f β) := by
  rw [send_hol_first f hη hv hb,show m + p = p + p + k by rw [h,Nat.add_right_comm],
    Nat.add_mul, pow_add,Nat.add_mul, pow_add,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

theorem send_hol_same {v β : Local V} (hη : η ∈ degree U m 0)
    (hv : v ∈ degree V m 0) (hb : β ∈ degree V 0 q) :
    send f η q (v * β) = send f η 0 v * pull f β := by
  rw [send_hol_drop f hη hv hb (k := 0) rfl,Nat.zero_mul,pow_zero,one_smul]

theorem send_dz_same {β : Local V} (hη : η ∈ degree U m 0) (hb : β ∈ degree V 0 q) :
    send f η q (dz V * β) = η * pull f β := by
  rw [send_hol_same f hη (dz_degree V) hb,send_dz]

section Hypersurface
variable {W : Opens (H (n+1))} {G : H n → H (n+1)} (g : Substitution G U W)

/-- In codimension one, the sign is negative exactly in odd
antiholomorphic degree. -/
theorem send_hol_succ {v β : Local W} (hη : η ∈ degree U n 0)
    (hv : v ∈ degree W (n+1) 0) (hb : β ∈ degree W 0 q) :
    send g η q (v * β) = (-1 : ℂ)^q • (send g η 0 v * pull g β) := by
  rw [send_hol_drop g hη hv hb (k := 1) rfl,Nat.one_mul]

theorem send_dz_succ {β : Local W} (hη : η ∈ degree U n 0) (hb : β ∈ degree W 0 q) :
    send g η q (dz W * β) = (-1 : ℂ)^q • (η * pull g β) := by
  rw [send_hol_succ g hη (dz_degree W) hb,send_dz]

end Hypersurface
end ANNS.ChapterIII.Bidegree.WithFrame.TopSlot

#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_hol_first
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_hol_drop
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_hol_same
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_hol_succ
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_dz_same
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.send_dz_succ