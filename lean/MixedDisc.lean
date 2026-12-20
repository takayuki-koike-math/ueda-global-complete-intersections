import PowerBound
import PrincipalPart

/-!
# Mixed chart discs and the reduction to the inner cover

The j-coordinate disc need only lie in the k chart when its center is
in the inner k set. Its image in the k chart can move in the base.
The comparison of the two radii occurs only on its boundary.
-/
namespace KT3.Laurent
open Filter Metric KT3.PrincipalPart KT3.Gluing
open ANNS.ChapterIII.FiberExpansion.Laurent
open scoped Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : ChartPair E J} {S : Set (ChartPair E J)}
  {a : J → ℕ → ℂ} {c : J → ℂ} {m : ℕ} {M H R ρ : ℝ}

theorem poleSum_part (a : J → ℕ → ℂ) (m : ℕ) (j : J) (w : ℂ) :
    poleSum a m j w = part m (fun i => a j (i+1)) w := by
  unfold poleSum part
  refine Finset.sum_bij' (fun l _ => l-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_range,Finset.mem_Icc] at *
    omega
  · intro i hi
    simp only [Finset.mem_range,Finset.mem_Icc] at *
    omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    omega
  · intro i _
    omega
  · intro l hl
    simp only [Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1]

theorem poleSum_exterior (hρ : 0 < ρ)
    (hb : ∀ j w, ‖w‖ = ρ → ‖poleSum a m j w‖ ≤ M)
    (j : J) {w : ℂ} (hw : ρ ≤ ‖w‖) : ‖poleSum a m j w‖ ≤ M := by
  simp only [poleSum_part] at hb ⊢
  exact exterior hρ (fun z hz => hb j z (mem_sphere_zero_iff_norm.mp hz)) hw

/-- A fixed transverse slice. The pullback property just tests
holomorphic base functions in the k chart along the slice. -/
structure MixedDisc (S : Set (ChartPair E J)) (D : ChartPair E J) (R ρ : ℝ) where
  path : ℂ → E
  center : path 0 = D.p
  germ : AnalyticAt ℂ path 0
  base : ∀ᶠ z in 𝓝 (0 : ℂ), D.left (path z) = D.left D.p
  transverse : ∀ᶠ z in 𝓝 (0 : ℂ), D.w (path z) = z
  rightHol : AnalyticOnNhd ℂ (fun z => D.wk (path z)) (closedBall 0 R)
  nonzero : ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → D.wk (path z) ≠ 0
  radius : ∀ z ∈ Loop R, ρ ≤ ‖D.wk (path z)‖
  pull : ∀ b : J → ℂ, (∀ A ∈ S, AnalyticAt ℂ (fun x => b (A.left x)) A.p) →
    AnalyticOnNhd ℂ (fun z => b (D.right (path z))) (closedBall 0 R)

def MixedDisc.difference (d : MixedDisc S D R ρ) (a : J → ℕ → ℂ) (c : J → ℂ) (m : ℕ)
    (z : ℂ) : ℂ :=
  if z = 0 then c (D.left D.p) - D.t⁻¹ ^ m * c (D.right D.p)
  else D.t⁻¹ ^ m * poleSum a m (D.right (d.path z)) (D.wk (d.path z)) -
    poleSum a m (D.left D.p) z

theorem MixedDisc.regular (d : MixedDisc S D R ρ) (hD : D ∈ S)
    (hc : ∀ A ∈ S, A.Compatible a c m) :
    AnalyticOnNhd ℂ (d.difference a c m) (closedBall 0 R) := by
  intro z hz
  by_cases h : z = 0
  · subst z
    obtain ⟨hj,hk,hg⟩ := hc D hD
    obtain ⟨g,ha,hg0,he⟩ := cech_constant m D.t
      (Pj := fun x => poleSum a m (D.left x) (D.w x))
      (Pk := fun x => poleSum a m (D.right x) (D.wk x))
      (cj := fun x => c (D.left x)) (ck := fun x => c (D.right x))
      D.hw D.hw0 hj.2 hk.2 hg
    have ht : Tendsto d.path (𝓝 0) (𝓝 D.p) := by
      rw [← d.center]
      exact d.germ.continuousAt
    rw [← d.center] at ha
    apply (ha.comp d.germ).congr
    filter_upwards [ht.eventually he,d.base,d.transverse] with y hy hby hwy
    change g (d.path y) = _
    by_cases h0 : y = 0
    · subst y
      simp only [difference,ite_true,d.center,hg0]
    · rw [difference,ite_eq_right h0,← hy (hwy.symm ▸ h0),hby,hwy]
  · have hk : AnalyticAt ℂ
        (fun y => poleSum a m (D.right (d.path y)) (D.wk (d.path y))) z := by
      refine Finset.analyticAt_fun_sum (Finset.Icc 1 m)
        (f := fun l y => a (D.right (d.path y)) l * (D.wk (d.path y))⁻¹ ^ l) ?_
      intro l hl
      exact (d.pull (fun j => a j l) (fun A hA => (hc A hA).1.1 l hl) z hz).mul
        (((d.rightHol z hz).inv (d.nonzero z hz h)).pow l)
    have hj : AnalyticAt ℂ (fun y => poleSum a m (D.left D.p) y) z := by
      exact Finset.analyticAt_fun_sum (Finset.Icc 1 m)
        (f := fun l y => a (D.left D.p) l * y⁻¹ ^ l)
        (fun l _ => analyticAt_const.mul ((analyticAt_id.inv h).pow l))
    refine (((analyticAt_const (v := D.t⁻¹ ^ m)).mul hk).sub hj).congr ?_
    filter_upwards [eventually_ne_nhds h] with y hy
    simp only [difference,ite_eq_right hy,Pi.sub_apply,Pi.mul_apply]

theorem MixedDisc.gamma_bound (d : MixedDisc S D R ρ) (hD : D ∈ S)
    (hR : 0 < R) (hρ : 0 < ρ) (hc : ∀ A ∈ S, A.Compatible a c m)
    (hb : ∀ j w, ‖w‖ = ρ → ‖poleSum a m j w‖ ≤ M) :
    ‖c (D.left D.p) - D.t⁻¹ ^ m * c (D.right D.p)‖ ≤ M := by
  have ht : ‖D.t⁻¹ ^ m‖ = 1 := by rw [norm_pow,norm_inv,D.unit,inv_one,one_pow]
  have hh := overlap_bound (a := fun i => a (D.left D.p) (i+1)) (m := m) (M := M)
    hR hρ (d.regular hD hc) ht
    (fun z i => a (D.right (d.path z)) (i+1)) d.radius
    (fun z _ y hy => by
      rw [← poleSum_part]
      exact hb _ _ (mem_sphere_zero_iff_norm.mp hy))
    (fun z hz => by rw [difference,ite_eq_right (nz hR hz),poleSum_part,poleSum_part])
  simpa only [difference,ite_true] using hh

def MixedCover (S : Set (ChartPair E J)) (I : Set J) (R ρ : ℝ) : Prop :=
  ∀ j : J, ∃ D ∈ S, D.left D.p = j ∧ D.right D.p ∈ I ∧ Nonempty (MixedDisc S D R ρ)

theorem MixedCover.outer {I : Set J} (d : MixedCover S I R ρ) (hR : 0 < R) (hρ : 0 < ρ)
    (hc : ∀ A ∈ S, A.Compatible a c m)
    (hb : ∀ j w, ‖w‖ = ρ → ‖poleSum a m j w‖ ≤ M)
    (hi : ∀ j ∈ I, ‖c j‖ ≤ H) (j : J) : ‖c j‖ ≤ H + M := by
  obtain ⟨D,hD,rfl,hk,⟨disc⟩⟩ := d j
  have hg := disc.gamma_bound hD hR hρ hc hb
  have ht : ‖D.t⁻¹ ^ m * c (D.right D.p)‖ ≤ H := by
    rw [norm_mul,norm_pow,norm_inv,D.unit,inv_one,one_pow,one_mul]
    exact hi _ hk
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hg ht).trans_eq (add_comm _ _))

end
end KT3.Laurent

#print axioms KT3.Laurent.poleSum_part
#print axioms KT3.Laurent.poleSum_exterior
#print axioms KT3.Laurent.MixedDisc.regular
#print axioms KT3.Laurent.MixedDisc.gamma_bound
#print axioms KT3.Laurent.MixedCover.outer
