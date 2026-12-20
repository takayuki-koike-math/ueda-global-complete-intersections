import ANNS.ChapterIII.PolydiscBound
import ANNS.ChapterIII.FiberCircleFunctional
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
An open set of directions suffices to control a family of homogeneous blocks.
The index J can include all points of all relatively compact charts.
The ANNS ambient model is Euclidean, the final bounds are on coordinate polydiscs.
-/

namespace KT3.Directions

open Set Metric Filter ANNS.ChapterIII.Hardy ANNS.ChapterIII.PowerSeries
open ANNS.ChapterIII.FiberExpansion.Laurent
open scoped Topology
noncomputable section

variable {ι J : Type} [Fintype ι] {c : J → (ι → ℕ) → ℂ} {U : Set (W ι)}

private theorem baire_bound (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, ∃ M : ℝ, 1 ≤ M ∧ ∀ j (n : ℕ), ‖block (c j) (n+1) x‖ ≤ M^(n+1)) :
    ∃ a : W ι, ∃ δ N : ℝ, 0 < δ ∧ 1 ≤ N ∧
      ∀ x ∈ ball a δ, ∀ j (n : ℕ), ‖block (c j) (n+1) x‖ ≤ N^(n+1) := by
  let _ := ho.baireSpace
  let _ := hne.to_subtype
  let F (k : ℕ) := {x : U | ∀ j : J, ∀ n : ℕ,
    ‖block (c j) (n+1) x.val‖ ≤ ((k : ℝ) + 1)^(n+1)}
  have hc (k : ℕ) : IsClosed (F k) := by
    simp only [F, Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun n => isClosed_le ?_ continuous_const
    unfold block mono
    fun_prop
  have hu : ⋃ k, F k = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨M,hM,hm⟩ := h x.val x.property
    obtain ⟨k,hk⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨k, fun j n => (hm j n).trans
      (pow_le_pow_left₀ (zero_le_one.trans hM) (by linarith) _)⟩
  obtain ⟨k,a,ha⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (ho.isOpenMap_subtypeVal _ isOpen_interior)
    a.val ⟨a,ha,rfl⟩
  refine ⟨a.val,δ,k+1,hδ,by simp,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hs hx
  exact (show y ∈ F k from interior_subset hy)

/-- A bound on a ball away from the origin controls an entire bounded set.
On a large circle, x + t a = t (a + x/t). Apply the maximum principle at zero. -/
theorem block_extrapolation {a x : W ι} {δ N R : ℝ} {n : ℕ} {b : (ι → ℕ) → ℂ}
    (hR : 0 < R) (hx : ‖x‖ < R * δ)
    (hb : ∀ y ∈ ball a δ, ‖block b n y‖ ≤ N^n) :
    ‖block b n x‖ ≤ (R*N)^n := by
  let g (t : ℂ) := block b n (x + t • a)
  have hg : Differentiable ℂ g := by
    simp only [g,block,mono,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    fun_prop
  have he (t : ℂ) (ht : t ∈ frontier (ball (0 : ℂ) R)) : ‖g t‖ ≤ (R*N)^n := by
    have hn : ‖t‖ = R := by
      simpa only [mem_sphere,dist_zero_right] using frontier_ball_subset_sphere ht
    have ht0 : t ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hR : 0 < ‖t‖)
    have hy : t⁻¹ • x + a ∈ ball a δ := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,norm_inv,hn]
      exact (inv_mul_lt_iff₀ hR).mpr hx
    have heq : x + t • a = t • (t⁻¹ • x + a) := by
      rw [smul_add,smul_inv_smul₀ ht0]
    unfold g
    rw [heq,block_smul,norm_mul,norm_pow,hn,mul_pow]
    exact mul_le_mul_of_nonneg_left (hb _ hy) (pow_nonneg hR.le _)
  have bnd := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hg.diffContOnCl he (subset_closure (mem_ball_self hR))
  simpa only [g,zero_smul,add_zero] using bnd

/-- All positive degrees and all parameters share the same exponential base. -/
theorem uniform_blocks (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, ∃ M : ℝ, 1 ≤ M ∧ ∀ j (n : ℕ), ‖block (c j) (n+1) x‖ ≤ M^(n+1)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j (n : ℕ), ∀ x ∈ closedPolydisc (fun _ : ι => 1),
      ‖block (c j) (n+1) x‖ ≤ B^(n+1) := by
  obtain ⟨a,δ,N,hδ,hN,hb⟩ := baire_bound ho hne h
  obtain ⟨D,hD⟩ := (closedPolydisc_compact (fun _ : ι => 1)).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  let R := max 1 (D/δ + 1)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R*N,one_le_mul_of_one_le_of_one_le hR hN,?_⟩
  intro j n x hx
  refine block_extrapolation (a := a) (δ := δ) (zero_lt_one.trans_le hR) ?_
    (fun y hy => hb y hy j n)
  apply lt_of_le_of_lt (hD x hx)
  exact (div_lt_iff₀ hδ).mp ((lt_add_one _).trans_le (le_max_right _ _))

theorem uniform_coefficients {B : ℝ}
    (h : ∀ j (n : ℕ), ∀ x ∈ closedPolydisc (fun _ : ι => 1),
      ‖block (c j) (n+1) x‖ ≤ B^(n+1)) (j : J) (n : ℕ) (a : ι → ℕ)
    (ha : ∑ i, a i = n+1) : ‖c j a‖ ≤ B^(n+1) := by
  have hi : ∀ y, sameRadii (positivePoint (fun _ : ι => 1)) y →
      ‖polynomialSum (c j) (indices ι (n+1)) y‖ ≤ B^(n+1) := by
    intro y hy
    exact h j n y (fun i => ((hy i).trans (norm_positivePoint (fun _ => zero_le_one) i)).le)
  have hh := isolate_bound hi (mem_indices.mpr ha)
  simpa [mono,positivePoint] using hh

/-- Affine representatives of directions, with the first coordinate singled out. -/
def direction (v : ι → ℂ) : W (Option ι) :=
  WithLp.toLp 2 (fun i => i.elim 1 v)

/-- An open set of affine directions suffices. There is no uniformity in v in
the assumption. The parameter j is arbitrary, including chart and base point. -/
theorem of_affine_directions {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    {b : J → (Option ι → ℕ) → ℂ}
    (h : ∀ v ∈ Ω, ∃ M : ℝ, 1 ≤ M ∧ ∀ j (n : ℕ),
      ‖block (b j) (n+1) (direction v)‖ ≤ M^(n+1)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j (n : ℕ), ∀ x ∈ closedPolydisc (fun _ : Option ι => 1),
      ‖block (b j) (n+1) x‖ ≤ B^(n+1) := by
  let ratio (x : W (Option ι)) (i : ι) := x (some i) / x none
  let S := {x : W (Option ι) | x none ≠ 0 ∧ ratio x ∈ Ω}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hc : ContinuousAt ratio x := continuousAt_pi.mpr fun i =>
      (show ContinuousAt (fun y : W (Option ι) => y (some i)) x by fun_prop).div
        (by fun_prop) hx.1
    have h0 : ContinuousAt (fun y : W (Option ι) => y none) x := by fun_prop
    have h1 : {y : W (Option ι) | y none ≠ 0} ∈ 𝓝 x :=
      h0 (show {z : ℂ | z ≠ 0} ∈ 𝓝 (x none) from isOpen_ne.mem_nhds hx.1)
    have h2 : ratio ⁻¹' Ω ∈ 𝓝 x := hc (ho.mem_nhds hx.2)
    exact inter_mem h1 h2
  obtain ⟨v,hv⟩ := hne
  have hp : S.Nonempty := by
    refine ⟨direction v,show (1:ℂ) ≠ 0 from one_ne_zero,?_⟩
    have : ratio (direction v) = v := by ext i; simp [ratio,direction]
    rwa [this]
  apply uniform_blocks hs hp
  intro x hx
  obtain ⟨M,hM,hb⟩ := h (ratio x) hx.2
  have he : x = x none • direction (ratio x) := by
    ext i
    cases i with
    | none => simp [direction]
    | some i => simp [direction,ratio,mul_div_cancel₀ _ hx.1]
  refine ⟨max 1 (‖x none‖ * M),le_max_left _ _,?_⟩
  intro j n
  calc
    _ = ‖x none‖^(n+1) * ‖block (b j) (n+1) (direction (ratio x))‖ := by
      conv => lhs; rw [he,block_smul,norm_mul,norm_pow]
    _ ≤ (‖x none‖ * M)^(n+1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hb j n) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (zero_le_one.trans hM))
      (le_max_right _ _) _

/-- The same estimate applies to each component of x times the scalar block. -/
theorem component_coefficient {b f : (ι → ℕ) → ℂ} {B : ℝ} {n : ℕ}
    (h : ∀ x ∈ closedPolydisc (fun _ : ι => 1), ‖block b (n+1) x‖ ≤ B^(n+1))
    (i : ι) (he : ∀ x, block f (n+2) x = block b (n+1) x * x i)
    (a : ι → ℕ) (ha : ∑ i, a i = n+2) : ‖f a‖ ≤ B^(n+1) := by
  have hi : ∀ y, sameRadii (positivePoint (fun _ : ι => 1)) y →
      ‖polynomialSum f (indices ι (n+2)) y‖ ≤ B^(n+1) := by
    intro y hy
    have hn (k : ι) : ‖y k‖ = 1 := (hy k).trans (norm_positivePoint (fun _ => zero_le_one) k)
    change ‖block f (n+2) y‖ ≤ _
    rw [he,norm_mul,hn,mul_one]
    exact h y (fun k => (hn k).le)
  simpa [mono,positivePoint] using isolate_bound hi (mem_indices.mpr ha)

/-- Normal convergence in every smaller closed polydisc, simultaneously in j.
Take the multiplier g to be 1 for the common factor, or x i for a component. -/
theorem uniform_series {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hsmall : B * t < 1)
    (h : ∀ j (n : ℕ), ∀ x ∈ closedPolydisc (fun _ : ι => 1),
      ‖block (c j) (n+1) x‖ ≤ B^(n+1))
    (g : W ι → ℂ) (hg : ∀ x ∈ closedPolydisc (fun _ : ι => t), ‖g x‖ ≤ 1) :
    let u (n : ℕ) (p : J × W ι) := block (c p.1) (n+1) p.2 * g p.2
    TendstoUniformlyOn (fun T : Finset ℕ => fun p => ∑ n ∈ T, u n p)
      (fun p => ∑' n, u n p) atTop {p | p.2 ∈ closedPolydisc (fun _ : ι => t)} := by
  have hq : 0 ≤ B * t := mul_nonneg (zero_le_one.trans hB) ht.le
  have hs : Summable (fun n : ℕ => (B*t)^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq hsmall)
  intro u
  apply tendstoUniformlyOn_tsum hs
  intro n p hp
  have hx : p.2 ∈ closedPolydisc (fun _ : ι => t) := hp
  have hr : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hz : (t:ℂ)⁻¹ • p.2 ∈ closedPolydisc (fun _ : ι => 1) := by
    intro i
    change ‖(t:ℂ)⁻¹ * p.2 i‖ ≤ 1
    rw [norm_mul,norm_inv,hr,inv_mul_le_iff₀ ht,mul_one]
    exact hx i
  have hu := h p.1 n _ hz
  rw [block_smul,norm_mul,norm_pow,norm_inv,hr,inv_pow,inv_mul_le_iff₀ (pow_pos ht _)] at hu
  unfold u
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hg _ hx)).trans
  rw [mul_comm B t,mul_pow]
  exact hu

/-- It suffices to exhibit a circle for each direction separately. The data
include the identification of the coefficients on that circle. The degree
of a scalar block is one less than the degree of the corresponding term. -/
theorem of_directional_circles {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    {b : J → (Option ι → ℕ) → ℂ}
    (h : ∀ v ∈ Ω, ∃ (R C : ℝ) (f : J → ℂ → ℂ), 0 < R ∧ 0 < C ∧
      (∀ j, ∀ z ∈ Loop R, ‖f j z‖ ≤ C) ∧
      ∀ j (n : ℕ), block (b j) (n+1) (direction v) =
        coefficient R (f j) (↑(n+2 : ℕ))) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j (n : ℕ), ∀ x ∈ closedPolydisc (fun _ : Option ι => 1),
      ‖block (b j) (n+1) x‖ ≤ B^(n+1) := by
  apply of_affine_directions ho hne
  intro v hv
  obtain ⟨R,C,f,hR,hC,hf,he⟩ := h v hv
  let A := max 1 (C * R⁻¹)
  let D := max 1 R⁻¹
  have ha : 1 ≤ A := le_max_left _ _
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨A * D,one_le_mul_of_one_le_of_one_le ha hd,?_⟩
  intro j n
  rw [he j n]
  refine (coefficient_bound hR _ (hf j)).trans ?_
  rw [zpow_neg,zpow_natCast,← inv_pow,pow_succ R⁻¹ (n+1),mul_pow]
  have bound : C * R⁻¹ ≤ A^(n+1) := by
    apply (le_max_right 1 _).trans
    rw [pow_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans ha) (one_le_pow₀ ha)
  rw [mul_comm (R⁻¹ ^ (n+1)),← mul_assoc]
  exact mul_le_mul bound (pow_le_pow_left₀ (inv_nonneg.mpr hR.le) (le_max_right _ _) _)
    (by positivity) (pow_nonneg (zero_le_one.trans ha) _)

end
end KT3.Directions

#print axioms KT3.Directions.block_extrapolation
#print axioms KT3.Directions.uniform_blocks
#print axioms KT3.Directions.uniform_coefficients
#print axioms KT3.Directions.of_directional_circles
#print axioms KT3.Directions.of_affine_directions
#print axioms KT3.Directions.component_coefficient
#print axioms KT3.Directions.uniform_series
