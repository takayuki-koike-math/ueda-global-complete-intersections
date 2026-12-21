import ANNS.ChapterIII.HardyBlocks

/-! # Scalar change of frame on vector-valued homogeneous terms

The homogeneous degree is d+2. We use the Hardy decomposition only to
recover coefficients from a polynomial identity in the normal variables.
-/
open scoped Classical
open ANNS.ChapterIII.Hardy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace KT3.JetEquations
noncomputable section
variable {ι : Type} [Fintype ι] {d : ℕ}

abbrev Entries (ι : Type) [Fintype ι] (d : ℕ) :=
  ι × ↥(indices ι (d+2))

def coeff (v : Entries ι d → ℂ) (l : ι) (a : ι → ℕ) : ℂ :=
  if ha : a ∈ indices ι (d+2) then v (l,⟨a,ha⟩) else 0

def homogeneous (v : Entries ι d → ℂ) (l : ι) (z : W ι) :=
  block (coeff v l) (d+2) z

theorem block_zero [Nonempty ι] {c : (ι → ℕ) → ℂ} {k : ℕ}
    (h : ∀ z, block c k z = 0) (a : ι → ℕ) (ha : a ∈ indices ι k) : c a = 0 := by
  have e := orthogonal_expansion (indices ι k) c
  unfold block at h
  simp only [h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    MeasureTheory.integral_zero] at e
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => mul_nonneg (sq_nonneg ‖c b‖) (moment_pos b).le)).mp e.symm a ha
  have hn := (mul_eq_zero.mp he).resolve_right (moment_pos a).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

theorem homogeneous_injective [Nonempty ι] :
    Function.Injective (homogeneous (ι := ι) (d := d)) := by
  intro f g he
  funext a
  rcases a with ⟨l,a,ha⟩
  have hz : ∀ z, block (fun b => coeff f l b - coeff g l b) (d+2) z = 0 := by
    intro z
    simp only [block,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (congrFun he l) z)
  simpa only [coeff,dite_eq_left ha,sub_eq_zero] using block_zero hz a ha

def difference (t : ℂ) (f g : Entries ι d → ℂ) : Entries ι d → ℂ :=
  fun a => t⁻¹ ^ (d+1) * g a - f a

theorem difference_apply {t : ℂ} (ht : t ≠ 0) (f g : Entries ι d → ℂ)
    (l : ι) (z : W ι) :
    homogeneous (difference t f g) l z =
      t * homogeneous g l (t⁻¹ • z) - homogeneous f l z := by
  unfold homogeneous block
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff,coeff,coeff,dite_eq_left ha,dite_eq_left ha,dite_eq_left ha,
    difference,mono_smul,mem_indices.mp ha,pow_succ t⁻¹ (d+1)]
  calc
    _ = (t * t⁻¹) * (t⁻¹ ^ (d+1) * g (l,⟨a,ha⟩)) * mono a z -
        f (l,⟨a,ha⟩) * mono a z := by rw [mul_inv_cancel₀ ht,one_mul,sub_mul]
    _ = _ := by ring

theorem difference_iff [Nonempty ι] {t : ℂ} (ht : t ≠ 0)
    (f g b : Entries ι d → ℂ) :
    (∀ a, t⁻¹ ^ (d+1) * g a - f a = b a) ↔
      ∀ l z, t * homogeneous g l (t⁻¹ • z) - homogeneous f l z = homogeneous b l z := by
  constructor
  · intro h l z
    rw [← difference_apply ht,show difference t f g = b from funext h]
  · intro h
    have eq : difference t f g = b := by
      apply homogeneous_injective
      funext l z
      rw [difference_apply ht,h l z]
    exact congrFun eq

end
end KT3.JetEquations
#print axioms KT3.JetEquations.block_zero
#print axioms KT3.JetEquations.homogeneous_injective
#print axioms KT3.JetEquations.difference_apply
#print axioms KT3.JetEquations.difference_iff
