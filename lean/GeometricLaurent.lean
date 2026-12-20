import ActualPole

/-!
# From coordinate changes to the actual-pole test in Proposition 4.1

The coefficient bundle and the bound on the pole order are arbitrary.
Only the punctured transverse germ is used. Both traces evaluate the same
holomorphic coefficient family, even when the second base coordinate moves.
-/

open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion

namespace KT3.Leading
noncomputable section

variable {Y : TopCat.{0}} {I : Type} {U : I → Opens Y}
    {A : ComplexGeometry.Atlas Y} {a N : Edges U Torus}
    {ν : ℕ} {f : ℕ → I → Y → ℂ} {j k : I} {p : Y}

/-- The finite polynomial includes the constant term. -/
def value (ν : ℕ) (f : ℕ → I → Y → ℂ) (j : I) (p : Y) (w : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (ν + 1), f l j p * w⁻¹ ^ l

/-- The transverse disc in chart j has fixed base point p. Its coordinates
in chart k are `(base w, w * L w)`. The normal transition in our convention
is the limit of `w_j / w_k`, so `L 0` is its inverse. -/
structure GeometricOverlap (a N : Edges U Torus) (ν : ℕ) (f : ℕ → I → Y → ℂ)
    (j k : I) (p : Y) where
  base : ℂ → Y
  L : ℂ → ℂ
  base_zero : base 0 = p
  base_cont : ContinuousAt base 0
  normal : L 0 = (transition N j k p)⁻¹
  ratio_cont : ContinuousAt L 0
  glue : (fun w => transition a j k p * value ν f k (base w) (w * L w) - value ν f j p w)
    =O[𝓝[≠] (0 : ℂ)] (fun w => w)

namespace GeometricOverlap

/-- Use the same transverse sequence on both sides. The open chart
condition gives membership for the moving base point eventually. -/
theorem traces (D : GeometricOverlap a N ν f j k p)
    (hol : ∀ l ≤ ν, Hol A U (f l)) (hj : p ∈ U j) (hk : p ∈ U k)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝[≠] 0)) :
    ∃ L : Trace ν (fun l => f l j p) 1 z,
    ∃ R : Trace ν (fun l => f l k p) (transition N j k p) z,
    Samples (U := U) L f j ∧ Samples (U := U) R f k ∧
    Tendsto (fun n => transition a j k p * eval ν R.c R.w n - eval ν L.c L.w n)
      atTop (𝓝 0) := by
  obtain ⟨hz0, hnz⟩ := tendsto_nhdsWithin_iff.mp hz
  have hbase : Tendsto (fun n => D.base (z n)) atTop (𝓝 p) := by
    simpa only [D.base_zero, Function.comp_def] using D.base_cont.tendsto.comp hz0
  have hu : transition N j k p ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [transition, point_norm]
    exact one_ne_zero
  have hL : Tendsto (fun n => D.L (z n)) atTop (𝓝 (transition N j k p)⁻¹) := by
    simpa only [D.normal, Function.comp_def] using D.ratio_cont.tendsto.comp hz0
  have hleft : Tendsto (fun n => z n * (z n)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hnz] with n hn
    exact (mul_inv_cancel₀ hn).symm
  have hright : Tendsto (fun n => z n * (z n * D.L (z n))⁻¹)
      atTop (𝓝 (transition N j k p)) := by
    have h := hL.inv₀ (inv_ne_zero hu)
    rw [inv_inv] at h
    apply h.congr'
    filter_upwards [hnz] with n hn
    rw [mul_inv, mul_inv_cancel_left₀ hn]
  let L : Trace ν (fun l => f l j p) 1 z :=
    ⟨z, fun l _ => f l j p, hleft, fun _ _ => tendsto_const_nhds⟩
  let R : Trace ν (fun l => f l k p) (transition N j k p) z :=
    ⟨fun n => z n * D.L (z n), fun l n => f l k (D.base (z n)), hright,
      fun l hl => (hol l hl k p hk).continuousAt.tendsto.comp hbase⟩
  refine ⟨L, R, Eventually.of_forall (fun _ => ⟨p, hj, fun _ _ => rfl⟩), ?_, ?_⟩
  · filter_upwards [hbase.eventually ((U k).isOpen.eventually_mem hk)] with n hn
    exact ⟨_, hn, fun _ _ => rfl⟩
  · exact (D.glue.comp_tendsto hz).trans_tendsto hz0

/-- A local identity with a continuous quotient implies the overlap estimate
even when the polynomial has no meaningful value on the divisor. -/
theorem isBigO_of_quotient {E : Type*} [TopologicalSpace E] {x : E}
    {g w e : E → ℂ} (he : ContinuousAt e x)
    (hg : ∀ᶠ y in 𝓝 x, w y ≠ 0 → g y = w y * e y) :
    g =O[𝓝[{y | w y ≠ 0}] x] w := by
  have ht := (he.tendsto.mono_left (nhdsWithin_le_nhds (s := {y | w y ≠ 0}))).isBigO_one ℂ
  have hb := (isBigO_refl w _).mul ht
  simp only [mul_one] at hb
  apply hb.congr' _ EventuallyEq.rfl
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hn
  exact (hy hn).symm

/-- Discard positive-order tails measured in the two different transverse
coordinates. The ratio need only be continuous at the overlap point. -/
theorem glue_of_tails {E : Type*} [TopologicalSpace E] {x : E} {τ : ℂ}
    {wj wk L qj qk vj vk : E → ℂ}
    (hL : ContinuousAt L x) (hw : ∀ᶠ y in 𝓝 x, wk y = wj y * L y)
    (hj : (fun y => qj y - vj y) =O[𝓝[{y | wj y ≠ 0}] x] wj)
    (hk : (fun y => qk y - vk y) =O[𝓝[{y | wj y ≠ 0}] x] wk)
    (hg : (fun y => τ * qk y - qj y) =O[𝓝[{y | wj y ≠ 0}] x] wj) :
    (fun y => τ * vk y - vj y) =O[𝓝[{y | wj y ≠ 0}] x] wj := by
  have h : wk =O[𝓝[{y | wj y ≠ 0}] x] wj :=
    isBigO_of_quotient hL (hw.mono fun _ hy _ => hy)
  have ht := (hg.sub ((hk.trans h).const_mul_left τ)).add hj
  refine ht.congr' (Eventually.of_forall fun _ => ?_) EventuallyEq.rfl
  ring

/-- Obtain the transverse input from a germ in an arbitrary ambient chart.
The inverse chart along the transverse axis is `σ`. The two base projections
are `bj` and `bk`. Only the first is fixed along this axis. -/
def ofAmbient {E : Type*} [TopologicalSpace E] (x : E)
    (σ : ℂ → E) (bj bk : E → Y) (wj wk L : E → ℂ)
    (hσ : ContinuousAt σ 0) (hx : σ 0 = x)
    (hb : ∀ᶠ w in 𝓝 (0 : ℂ), bj (σ w) = p)
    (hz : ∀ᶠ w in 𝓝 (0 : ℂ), wj (σ w) = w)
    (hb0 : bk x = p) (hbk : ContinuousAt bk x)
    (hL : ContinuousAt L x) (hn : L x = (transition N j k p)⁻¹)
    (hw : ∀ᶠ y in 𝓝 x, wk y = wj y * L y)
    (hg : (fun y => transition a j k p * value ν f k (bk y) (wk y) -
      value ν f j (bj y) (wj y)) =O[𝓝[{y | wj y ≠ 0}] x] wj) :
    GeometricOverlap a N ν f j k p where
  base := bk ∘ σ
  L := L ∘ σ
  base_zero := by rw [Function.comp_apply, hx, hb0]
  base_cont := by
    rw [← hx] at hbk
    exact hbk.comp hσ
  normal := by rw [Function.comp_apply, hx, hn]
  ratio_cont := by
    rw [← hx] at hL
    exact hL.comp hσ
  glue := by
    have ht : Tendsto σ (𝓝 0) (𝓝 x) := hx ▸ hσ.tendsto
    have h : Tendsto σ (𝓝[≠] 0) (𝓝[{y | wj y ≠ 0}] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hz.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w he hw'
      exact he.trans_ne hw'
    refine (hg.comp_tendsto h).congr' ?_ (hz.filter_mono nhdsWithin_le_nhds)
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hz.filter_mono nhdsWithin_le_nhds,
      (ht.eventually hw).filter_mono nhdsWithin_le_nhds] with w h1 h2 h3
    simp only [Function.comp_apply, h1, h3, h2]

end GeometricOverlap

/-- Construction of `LaurentData` directly from local coordinate changes.
No sequence, limit of ratios or identification of an actual pole is input. -/
def LaurentData.ofGeometry (f : ℕ → I → Y → ℂ) (hol : ∀ l ≤ ν, Hol A U (f l))
    (normalized : HasValue U (f 0))
    (overlap : ∀ j k p, p ∈ U j → p ∈ U k → Nonempty (GeometricOverlap a N ν f j k p)) :
    LaurentData A a N ν where
  f := f
  hol := hol
  normalized := normalized
  overlap j k p hj hk := by
    obtain ⟨D⟩ := overlap j k p hj hk
    obtain ⟨z, hz⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℂ))
    obtain ⟨L, R, hL, hR, hg⟩ := D.traces hol hj hk hz
    exact ⟨z, L, R, (tendsto_nhdsWithin_iff.mp hz).1, hL, hR, hg⟩

end
end KT3.Leading

#print axioms KT3.Leading.GeometricOverlap.traces
#print axioms KT3.Leading.LaurentData.ofGeometry

#print axioms KT3.Leading.GeometricOverlap.isBigO_of_quotient
#print axioms KT3.Leading.GeometricOverlap.glue_of_tails
#print axioms KT3.Leading.GeometricOverlap.ofAmbient