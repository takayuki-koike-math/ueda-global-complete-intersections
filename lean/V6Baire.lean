import SliceGrowth

/-! # Lemma 3.3. Convergence from the one-variable restrictions

The compact sets K j represent the closures of the inner charts. The
normal dimension is r+1. Index d corresponds to degree d+2 in the vector
series and degree d+1 in its common scalar factor.
-/

open Filter Set ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Hardy ANNS.ChapterIII.PowerSeries
open scoped Topology

noncomputable section
namespace KT3.CI

variable {Y J : Type} [TopologicalSpace Y] {r : ℕ}

namespace BaireSeries

def vectorBlock (F : (Fin (r+1) → ℕ) → H (r+1)) (d : ℕ) (u : H (r+1)) : H (r+1) :=
  fun i => block (fun k => F k i) (d+2) (WithLp.toLp 2 u)

def factorBlock (c : (Fin (r+1) → ℕ) → ℂ) (d : ℕ) (u : H (r+1)) : ℂ :=
  block c (d+1) (WithLp.toLp 2 u)

variable {E : Type} [NormedAddCommGroup E]

/-- Absolute convergence and local uniform convergence of the finite sums
on K times the open polydisc of radius R, using the maximum norm. -/
def LocallySums (K : Set Y) (R : ℝ) (f : ℕ → Y × H (r+1) → E) : Prop :=
  (∀ z ∈ K ×ˢ {u | ‖u‖ < R}, Summable (fun d => ‖f d z‖)) ∧
  TendstoLocallyUniformlyOn (fun T : Finset ℕ => fun z => ∑ d ∈ T, f d z)
    (fun z => ∑' d, f d z) atTop (K ×ˢ {u | ‖u‖ < R})

private theorem locally_sums [CompleteSpace E] {K : Set Y} {B : ℝ} (hB : 1 ≤ B)
    {f : ℕ → Y × H (r+1) → E}
    (h : ∀ t : ℝ, 0 < t → B*t < 1 → ∀ d z, z.1 ∈ K → ‖z.2‖ ≤ t →
      ‖f d z‖ ≤ (B*t)^(d+1)) : LocallySums K B⁻¹ f := by
  have hpos : 0 < B := zero_lt_one.trans_le hB
  have small (u : H (r+1)) (hu : ‖u‖ < B⁻¹) :
      ∃ t : ℝ, ‖u‖ < t ∧ 0 < t ∧ B*t < 1 := by
    obtain ⟨t,ht,hs⟩ := exists_between hu
    exact ⟨t,ht,(norm_nonneg _).trans_lt ht,(lt_div_iff₀' hpos).mp (by rwa [one_div])⟩
  have geom (t : ℝ) (ht : 0 < t) (hs : B*t < 1) :
      Summable (fun d : ℕ => (B*t)^(d+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (mul_pos hpos ht).le hs)
  constructor
  · intro z hz
    obtain ⟨t,hu,ht,hs⟩ := small z.2 hz.2
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun d => h t ht hs d z hz.1 hu.le) (geom t ht hs)
  · apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε he z hz
    obtain ⟨t,hu,ht,hs⟩ := small z.2 hz.2
    let W := K ×ˢ {u : H (r+1) | ‖u‖ < t}
    have hw : W ∈ 𝓝[K ×ˢ {u | ‖u‖ < B⁻¹}] z := by
      have ho : {p : Y × H (r+1) | ‖p.2‖ < t} ∈ 𝓝 z :=
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hu
      exact mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ho)) (fun _ hp => ⟨hp.1.1,hp.2⟩)
    have hun := tendstoUniformlyOn_tsum (f := f) (s := W) (geom t ht hs)
      (fun d p hp => h t ht hs d p hp.1 (le_of_lt hp.2))
    exact ⟨W,hw,Metric.tendstoUniformlyOn_iff.mp hun ε he⟩

end BaireSeries

open BaireSeries

/-- Lemma 3.3. The directional germs may have different radii. The only
relation between the two given arrays of coefficients is the common-factor
identity on each compact set. -/
theorem lemma_3_3 [Finite J] (K : J → Set Y) (hk : ∀ j, IsCompact (K j))
    (F : J → Y → (Fin (r+1) → ℕ) → H (r+1))
    (c : J → Y → (Fin (r+1) → ℕ) → ℂ)
    (hf : ∀ j y, y ∈ K j → ∀ d u, vectorBlock (F j y) d u = factorBlock (c j y) d u • u)
    {Ω : Set (H r)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hg : ∀ v ∈ Ω, ∀ j, ∃ g, GermSums (K j) g
      (fun y d => vectorBlock (F j y) d (ray v) 0)) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ j y, y ∈ K j → ∀ k : Fin (r+1) → ℕ, 2 ≤ ∑ i, k i →
        ‖F j y k‖ ≤ B^((∑ i, k i)-1)) ∧
      ∀ j, LocallySums (K j) B⁻¹ (fun d z => vectorBlock (F j z.1) d z.2) ∧
        LocallySums (K j) B⁻¹ (fun d z => factorBlock (c j z.1) d z.2) := by
  let I := Σ j, ↥(K j)
  have hdir (v : H r) (hv : v ∈ Ω) :
      ∃ M : ℝ, 1 ≤ M ∧ ∀ p : I, ∀ d, ‖factorBlock (c p.1 p.2.val) d (ray v)‖ ≤ M^(d+1) := by
    obtain ⟨M,hM,hm⟩ := growth_finite hk (hg v hv)
    refine ⟨M,hM,?_⟩
    rintro ⟨j,y,hy⟩ d
    have h := hm j y hy d
    rwa [hf j y hy,Pi.smul_apply,smul_eq_mul,ray_zero,mul_one] at h
  obtain ⟨B,hB,hb⟩ := affine_uniform (c := fun p : I => c p.1 p.2.val) ho hne hdir
  refine ⟨B,hB,?_,?_⟩
  · intro j y hy k hk'
    let d := (∑ i, k i) - 2
    have hd : ∑ i, k i = d+2 := (Nat.sub_add_cancel hk').symm
    rw [hd,show d + 2 - 1 = d+1 by omega]
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg (zero_le_one.trans hB) _)).mpr
    intro l
    exact Directions.component_coefficient (f := fun a => F j y a l)
      (hb ⟨j,y,hy⟩ d) l (fun x => congrFun (hf j y hy d (WithLp.ofLp x)) l) k hd
  · intro j
    have bound (t : ℝ) (ht : 0 < t) (d : ℕ) (z : Y × H (r+1))
        (hy : z.1 ∈ K j) (hu : ‖z.2‖ ≤ t) :
        ‖factorBlock (c j z.1) d z.2‖ ≤ (B*t)^(d+1) := by
      let x := WithLp.toLp 2 z.2
      have hr : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      have hx : (t:ℂ)⁻¹ • x ∈ closedPolydisc (fun _ : Fin (r+1) => 1) := by
        intro a
        change ‖(t:ℂ)⁻¹ * z.2 a‖ ≤ 1
        rw [norm_mul,norm_inv,hr,inv_mul_le_iff₀ ht,mul_one]
        exact (norm_le_pi_norm _ _).trans hu
      have h := hb ⟨j,z.1,hy⟩ d _ hx
      rw [block_smul,norm_mul,norm_pow,norm_inv,hr,inv_pow,inv_mul_le_iff₀ (pow_pos ht _)] at h
      rw [mul_comm B t,mul_pow]
      exact h
    refine ⟨locally_sums hB ?_,locally_sums hB (fun t ht _ => bound t ht)⟩
    intro t ht hs d z hy hu
    rw [hf j z.1 hy,norm_smul]
    have ht' : t ≤ 1 := (le_mul_of_one_le_left ht.le hB).trans hs.le
    exact (mul_le_of_le_one_right (norm_nonneg _) (hu.trans ht')).trans (bound t ht d z hy hu)

end KT3.CI
end

#print axioms KT3.CI.lemma_3_3
