import LeadingClass

/-!
# A quantitative shortcut to the second half of (4.11)

Apply ANNS III.2.204 to the normalized constant terms on the inner cover.
This gives small parameters before any Montel extraction, for arbitrary
nonzero coefficient classes. Montel is still useful to control the functions.
-/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.DirectLimit
noncomputable section
variable {Y : TopCat.{0}} {I : Type} {U : I → Opens Y}
  {a N : Edges U Torus}


variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] (A : ComplexGeometry.Atlas Y)
  (hu : iSup U = ⊤) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : Cech.Class Y ℝ ≃ₗ[ℝ] E) {D : ℝ} (hD : Larger e.toLinearMap D)

include A hD in
theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : Edges U Torus) (hb : Cech.Closed b) (f : I → Y → ℂ)
      (δ : ℝ), 0 ≤ δ → Hol A U f → Residual U (transition b) f δ →
      1 ≤ supNorm U f → quotientLength e.toLinearMap D (Cech.classOf hu b hb) ≤ K * δ := by
  obtain ⟨K,hK,est⟩ := euclidean A hu hD
  refine ⟨K,hK,?_⟩
  intro b hb f δ hd hf hr hsize
  obtain ⟨hb',hle⟩ := (residual_iff hd).mp hr
  exact (le_mul_of_one_le_right (quotient_nonneg hD _) hsize).trans
    ((est b hb f hf hb').2.trans (mul_le_mul_of_nonneg_left hle hK.le))

include A hD in
omit [ConnectedSpace Y] in
theorem small_lift {z : Cech.Class Y Torus} (hz : z ≠ 0)
    (h : quotientLength e.toLinearMap D z < D) :
    ∃ x : Cech.Class Y ℝ, onClass Y turn x = z ∧
      ‖e x‖ < 2 * quotientLength e.toLinearMap D z := by
  have hi : z ∈ Set.range (onClass Y turn) := by
    by_contra he
    rw [quotient_outside _ _ he] at h
    exact (lt_irrefl D) h
  have hp : 0 < quotientLength e.toLinearMap D z :=
    lt_of_le_of_ne (quotient_nonneg hD _) (Ne.symm (mt (quotient_zero_iff A e hD _).mp hz))
  have hn : (lengths e.toLinearMap z).Nonempty := by
    obtain ⟨x,hx⟩ := hi
    exact ⟨_,x,hx,rfl⟩
  have hlt : sInf (lengths e.toLinearMap z) < 2 * quotientLength e.toLinearMap D z := by
    rw [← show quotientLength e.toLinearMap D z = sInf (lengths e.toLinearMap z) by
      rw [quotientLength,ite_eq_left hi]]
    linarith
  obtain ⟨r,⟨x,hx,he⟩,hr⟩ := exists_lt_of_csInf_lt hn hlt
  exact ⟨x,hx,he.trans_lt hr⟩

include A hD in
theorem normalized_limit (b : ℕ → Edges U Torus) (hb : ∀ n, Cech.Closed (b n))
    (f : ℕ → I → Y → ℂ) (δ : ℕ → ℝ) (hd : ∀ n, 0 ≤ δ n)
    (ht : Tendsto δ atTop (𝓝 0))
    (hf : ∀ n, Hol A U (f n)) (hr : ∀ n, Residual U (transition (b n)) (f n) (δ n))
    (hs : ∀ n, 1 ≤ supNorm U (f n))
    (hne : ∀ n, Cech.classOf hu (b n) (hb n) ≠ 0) :
    letI := unitaryMetric A e hD
    Tendsto (fun n => Cech.classOf hu (b n) (hb n)) atTop (𝓝 0) ∧
    ∃ (k : ℕ) (x : ℕ → Cech.Class Y ℝ), Tendsto (e ∘ x) atTop (𝓝 0) ∧
      ∀ n, onClass Y turn (x n) = Cech.classOf hu (b (n+k)) (hb (n+k)) := by
  let := unitaryMetric A e hD
  let a n := Cech.classOf hu (b n) (hb n)
  let q n := quotientLength e.toLinearMap D (a n)
  obtain ⟨K,_,est⟩ := uniform A hu e hD
  have hupp : Tendsto (fun n => K * δ n) atTop (𝓝 0) := by
    simpa using ht.const_mul K
  have hq : Tendsto q atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun n => quotient_nonneg hD _) (fun n => est _ _ _ _ (hd n) (hf n) (hr n) (hs n))
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hq.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm]
    change quotientLength e.toLinearMap D (a n - 0) < ε
    rwa [sub_zero]
  · obtain ⟨k,hk⟩ := eventually_atTop.mp (hq.eventually (gt_mem_nhds hD.pos))
    choose x he hx using fun n : ℕ =>
      small_lift A e hD (hne (n+k)) (hk _ (Nat.le_add_left k n))
    refine ⟨k,x,?_,he⟩
    have inc : StrictMono (fun n : ℕ => n + k) := fun _ _ h => Nat.add_lt_add_right h k
    have hlim : Tendsto (fun n => 2 * q (n+k)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (hq.comp inc.tendsto_atTop).const_mul (2 : ℝ)
    exact squeeze_zero_norm (fun n => (hx n).le) hlim

end
end KT3.DirectLimit
#print axioms KT3.DirectLimit.uniform
#print axioms KT3.DirectLimit.small_lift
#print axioms KT3.DirectLimit.normalized_limit
