import Countersequence

/-!
# Nonvanishing of a Montel limit, and gluing on mixed overlaps

We allow a rotation of each local frame. The norm argument only sees
the equality of absolute values with the normalized counterexamples.
-/
namespace KT3.Laurent
open Filter Set
open scoped Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Set (ChartPair E J)} {I : Set J} {R ρ₀ : ℝ}

theorem mixed_limit (X : Countersequence S I ρ₀)
    {D : ChartPair E J} (hD : D ∈ S) (hR : 0 < R) (hr : 0 < ρ₀)
    (hd : ∀ r, 0 < r → r ≤ ρ₀ → Nonempty (MixedDisc S D R r))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {l k t : ℕ → ℂ} {L K T : ℂ}
    (hl : Tendsto l atTop (𝓝 L)) (hk : Tendsto k atTop (𝓝 K))
    (ht : Tendsto t atTop (𝓝 T))
    (rotate : ∀ n, ‖l n - t n * k n‖ =
      ‖(X (φ n)).c (D.left D.p) - D.t⁻¹ ^ (X (φ n)).m * (X (φ n)).c (D.right D.p)‖) :
    L = T * K := by
  have hb (n : ℕ) : ‖l n - t n * k n‖ ≤ shrinking 1 (φ n) := by
    obtain ⟨hp,he⟩ := shrinking_mem hr (φ n)
    obtain ⟨disc⟩ := hd _ hp he
    rw [rotate]
    exact (disc.gamma_bound hD hR hp (X (φ n)).compatible (X (φ n)).circle).trans
      (X (φ n)).small.le
  have hz : ‖L - T*K‖ ≤ 0 :=
    le_of_tendsto_of_tendsto (hl.sub (ht.mul hk)).norm
      ((shrinking_zero 1).comp hφ.tendsto_atTop) (Eventually.of_forall hb)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

variable {A B : Type} [Fintype A] [TopologicalSpace B] [LocallyCompactSpace B]

/-- No maximum is assumed on the inner opens. A maximum is obtained
on the compact sets only after passage to the limit. -/
theorem montel_norm_one (X : Countersequence S I ρ₀)
    {U K : A → Set B} (ho : ∀ j, IsOpen (U j))
    (hc : ∀ j, IsCompact (K j)) (hs : ∀ j, K j ⊆ U j)
    (idx : A → B → J) (hcover : ∀ i ∈ I, ∃ j, ∃ x ∈ K j, idx j x = i)
    {u : A → ℕ → B → ℂ} (he : ∀ j n x, x ∈ U j → ‖u j n x‖ = ‖(X n).c (idx j x)‖)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : A → B → ℂ}
    (hg : ∀ j, ContinuousOn (g j) (U j))
    (ht : ∀ j, TendstoLocallyUniformlyOn (u j ∘ φ) (g j) atTop (U j)) :
    (∀ j, ∀ x ∈ U j, ‖g j x‖ ≤ 1) ∧ ∃ j, ∃ x ∈ K j, ‖g j x‖ = 1 := by
  have upper (j : A) (x : B) (hx : x ∈ U j) : ‖g j x‖ ≤ 1 := by
    have hb : Tendsto (fun n => 1 + shrinking 1 (φ n)) atTop (𝓝 (1:ℝ)) := by
      simpa only [Function.comp_def,add_zero] using
        (((shrinking_zero 1).comp hφ.tendsto_atTop).const_add 1)
    refine le_of_tendsto_of_tendsto ((ht j).tendsto_at hx).norm hb ?_
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,he j _ x hx]
      exact (X (φ n)).outer _
  refine ⟨upper,?_⟩
  let P := ⋃ j, (fun x => ‖g j x‖) '' K j
  have hP : IsCompact P := isCompact_iUnion fun j =>
    (hc j).image_of_continuousOn ((hg j).norm.mono (hs j))
  have hne : P.Nonempty := by
    obtain ⟨i,hi,_⟩ := (X 0).sharp 0 zero_lt_one
    obtain ⟨j,x,hx,_⟩ := hcover i hi
    exact ⟨_,mem_iUnion.mpr ⟨j,x,hx,rfl⟩⟩
  obtain ⟨b,hb,hmax⟩ := hP.exists_isMaxOn hne continuousOn_id
  change ∀ ⦃y : ℝ⦄, y ∈ P → y ≤ b at hmax
  obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp hb
  refine ⟨j,x,hx,le_antisymm (upper j x (hs j hx)) ?_⟩
  by_contra! h
  let δ := (1-‖g j x‖)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hv : ∀ᶠ n in atTop, ∀ i, ∀ y ∈ K i, dist (g i y) (u i (φ n) y) < δ := by
    apply eventually_all.mpr
    intro i
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact (ho i)).mp (ht i)
      (K i) (hs i) (hc i)
    exact Metric.tendstoUniformlyOn_iff.mp hu δ hδ
  obtain ⟨n,hn⟩ := hv.exists
  obtain ⟨i,hi,hnear⟩ := (X (φ n)).sharp (1-δ) (by linarith)
  obtain ⟨k,y,hy,rfl⟩ := hcover i hi
  rw [← he k _ y (hs k hy)] at hnear
  have hm : ‖g k y‖ ≤ ‖g j x‖ := hmax (mem_iUnion.mpr ⟨k,y,hy,rfl⟩)
  have hdist := hn k y hy
  rw [dist_comm,dist_eq_norm] at hdist
  unfold δ at *
  linarith [norm_le_norm_sub_add (u k (φ n) y) (g k y)]

end
end KT3.Laurent

#print axioms KT3.Laurent.mixed_limit
#print axioms KT3.Laurent.montel_norm_one
