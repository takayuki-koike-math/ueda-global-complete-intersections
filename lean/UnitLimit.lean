import ExtractLimit
import ANNS.ChapterIII.HolomorphicPrinciples

/-!
# A unit limit on a connected family of charts

The absolute values agree in the limit on each mixed overlap, before
choosing a convergent sequence of transition constants. One maximizing
chart suffices. Constancy propagates by the maximum principle. This
does not identify a limiting character or construct a global flat bundle.
-/
namespace KT3.Laurent
open Filter Set
open scoped Topology
noncomputable section
variable {E J A : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {S : Set (ChartPair E J)} {I : Set J} {R ρ₀ : ℝ}
local notation "V" => (Fin n → ℂ)

def Linked (S : Set (ChartPair E J)) (R ρ₀ : ℝ) (U : A → Set V)
    (idx : A → V → J) (j k : A) : Prop :=
  ∃ x ∈ U j, ∃ y ∈ U k, ∃ D ∈ S, idx j x = D.left D.p ∧ idx k y = D.right D.p ∧
    ∀ r, 0 < r → r ≤ ρ₀ → Nonempty (MixedDisc S D R r)

def ConnectedSlices (S : Set (ChartPair E J)) (R ρ₀ : ℝ) (U : A → Set V)
    (idx : A → V → J) : Prop :=
  ∀ j k, Relation.ReflTransGen
    (fun a b => Linked S R ρ₀ U idx a b ∨ Linked S R ρ₀ U idx b a) j k

theorem Linked.equal_norm (X : Countersequence S I ρ₀) (hR : 0 < R) (hr : 0 < ρ₀)
    {U : A → Set V} {idx : A → V → J} {u : A → ℕ → V → ℂ}
    (he : ∀ j k x, x ∈ U j → ‖u j k x‖ = ‖(X k).c (idx j x)‖)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : A → V → ℂ}
    (ht : ∀ j, TendstoLocallyUniformlyOn (u j ∘ φ) (g j) atTop (U j))
    {j k : A} (h : Linked S R ρ₀ U idx j k) :
    ∃ x ∈ U j, ∃ y ∈ U k, ‖g j x‖ = ‖g k y‖ := by
  obtain ⟨x,hx,y,hy,D,hD,ex,ey,hd⟩ := h
  refine ⟨x,hx,y,hy,?_⟩
  have hz : |‖g j x‖ - ‖g k y‖| ≤ 0 := by
    apply le_of_tendsto_of_tendsto
      ((((ht j).tendsto_at hx).norm.sub ((ht k).tendsto_at hy).norm).abs)
      ((shrinking_zero 1).comp hφ.tendsto_atTop)
    refine Eventually.of_forall fun i => ?_
    obtain ⟨hp,hle⟩ := shrinking_mem hr (φ i)
    obtain ⟨d⟩ := hd _ hp hle
    have hh := d.gamma_bound hD hR hp (X (φ i)).compatible (X (φ i)).circle
    have hb := (abs_norm_sub_norm_le _ _).trans (hh.trans (X (φ i)).small.le)
    simp only [norm_mul,norm_pow,norm_inv,D.unit,inv_one,one_pow,one_mul] at hb
    simp only [Function.comp_apply,he j _ x hx,he k _ y hy,ex,ey,shrinking]
    exact hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

theorem unit_constants {U : A → Set V} {idx : A → V → J} {g : A → V → ℂ}
    (ho : ∀ j, IsOpen (U j)) (hc : ∀ j, IsPreconnected (U j))
    (hg : ∀ j, AnalyticOnNhd ℂ (g j) (U j))
    (hb : ∀ j, ∀ x ∈ U j, ‖g j x‖ ≤ 1) (hone : ∃ j, ∃ x ∈ U j, ‖g j x‖ = 1)
    (conn : ConnectedSlices S R ρ₀ U idx)
    (agree : ∀ j k, Linked S R ρ₀ U idx j k →
      ∃ x ∈ U j, ∃ y ∈ U k, ‖g j x‖ = ‖g k y‖) :
    ∀ j, ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ x ∈ U j, g j x = b := by
  have propagate (j : A) (x : V) (hx : x ∈ U j) (he : ‖g j x‖ = 1) :
      ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ y ∈ U j, g j y = b := by
    have hm : IsLocalMax (norm ∘ g j) x :=
      ((ho j).eventually_mem hx).mono (fun y hy => (hb j y hy).trans_eq he.symm)
    have eq := ANNS.ChapterIII.Polydisc.maximum (ho j) (hc j)
      (hg j).differentiableOn hx hm
    exact ⟨g j x,he,fun _ hy => eq hy⟩
  obtain ⟨j,x,hx,h1⟩ := hone
  intro k
  induction conn j k with
  | refl => exact propagate j x hx h1
  | @tail a b _ link ih =>
    obtain ⟨z,hz,hconst⟩ := ih
    rcases link with h | h
    · obtain ⟨y,hy,w,hw,e⟩ := agree _ _ h
      exact propagate b w hw (by rw [← e,hconst y hy,hz])
    · obtain ⟨w,hw,y,hy,e⟩ := agree _ _ h
      exact propagate b w hw (by rw [e,hconst y hy,hz])

/-- A common subsequence and one fixed rotation per chart give
locally uniform convergence to 1. -/
theorem rotate_limit [Fintype A] (X : Countersequence S I ρ₀)
    (hR : 0 < R) (hr : 0 < ρ₀)
    {U K : A → Set V} (ho : ∀ j, IsOpen (U j)) (hc : ∀ j, IsPreconnected (U j))
    (hK : ∀ j, IsCompact (K j)) (hs : ∀ j, K j ⊆ U j)
    (idx : A → V → J) (cover : ∀ i ∈ I, ∃ j, ∃ x ∈ K j, idx j x = i)
    (conn : ConnectedSlices S R ρ₀ U idx)
    {u : A → ℕ → V → ℂ} (hf : ∀ j k, DifferentiableOn ℂ (u j k) (U j))
    (he : ∀ j k x, x ∈ U j → ‖u j k x‖ = ‖(X k).c (idx j x)‖) :
    ∃ (φ : ℕ → ℕ) (b : A → ℂ), StrictMono φ ∧ ∀ j, ‖b j‖ = 1 ∧
      TendstoLocallyUniformlyOn (fun i x => (b j)⁻¹ * u j (φ i) x)
        (fun _ => 1) atTop (U j) := by
  obtain ⟨g,φ,hφ,hg,hb,j,x,hx,h1⟩ := extract_limit X ho hK hs idx cover hf he
  have ht (i : A) := (hg i).2
  choose b hu hb' using unit_constants ho hc (fun i => (hg i).1) hb
    ⟨j,x,hs j hx,h1⟩ conn (fun _ _ h => h.equal_norm X hR hr he hφ ht)
  refine ⟨φ,b,hφ,fun k => ⟨hu k,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩⟩
  intro ε heps y hy
  obtain ⟨T,hT,hv⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp (ht k) ε heps y hy
  refine ⟨T ∩ U k,inter_mem hT self_mem_nhdsWithin,?_⟩
  filter_upwards [hv] with i hi
  intro z hz
  have hn : b k ≠ 0 := norm_ne_zero_iff.mp ((hu k).symm ▸ one_ne_zero)
  have e : 1 - (b k)⁻¹ * u k (φ i) z = (b k)⁻¹ * (g k z - u k (φ i) z) := by
    rw [hb' k z hz.2,mul_sub,inv_mul_cancel₀ hn]
  simp only [dist_eq_norm,e,norm_mul,norm_inv,hu k,inv_one,one_mul]
  simpa only [dist_eq_norm,Function.comp_apply] using hi z hz.1

/-- For each mixed overlap, convergence to 1 in the chosen frames
forces the transitions in those frames to converge to 1 as well.
This is a statement about scalars, not a topology on Picard groups. -/
theorem transition_limit (X : Countersequence S I ρ₀)
    {D : ChartPair E J} (hD : D ∈ S) (hR : 0 < R) (hr : 0 < ρ₀)
    (hd : ∀ r, 0 < r → r ≤ ρ₀ → Nonempty (MixedDisc S D R r))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {l k t : ℕ → ℂ} (hl : Tendsto l atTop (𝓝 1)) (hk : Tendsto k atTop (𝓝 1))
    (rotate : ∀ n, ‖l n - t n * k n‖ =
      ‖(X (φ n)).c (D.left D.p) - D.t⁻¹ ^ (X (φ n)).m * (X (φ n)).c (D.right D.p)‖) :
    Tendsto t atTop (𝓝 1) := by
  have he : Tendsto (fun n => l n - t n * k n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((shrinking_zero 1).comp hφ.tendsto_atTop) (fun i => norm_nonneg _) ?_
    intro i
    obtain ⟨hp,hle⟩ := shrinking_mem hr (φ i)
    obtain ⟨d⟩ := hd _ hp hle
    simp only [sub_zero,rotate i]
    exact (d.gamma_bound hD hR hp (X (φ i)).compatible (X (φ i)).circle).trans
      (X (φ i)).small.le
  have ha := (hl.sub he).div hk one_ne_zero
  rw [sub_zero,div_one] at ha
  apply ha.congr'
  filter_upwards [hk.eventually_ne one_ne_zero] with i hi
  simp only [Pi.div_apply,sub_sub_cancel,mul_div_cancel_right₀ _ hi]

end
end KT3.Laurent
#print axioms KT3.Laurent.transition_limit
#print axioms KT3.Laurent.Linked.equal_norm
#print axioms KT3.Laurent.unit_constants
#print axioms KT3.Laurent.rotate_limit
