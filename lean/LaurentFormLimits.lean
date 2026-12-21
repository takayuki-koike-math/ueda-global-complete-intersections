import CompactMoving
import ParallelPatchLimits
import ParallelFamily

/-! # Convergence of the actual local regularized forms
The Laurent sequence may be precomposed with any map tending to infinity.
A uses compact sets away from the pole. The B estimate uses filled discs
and the unit norm of the frames, even at points of the divisor. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.LaurentFamily
open Leading Laurent Set ComplexGeometry Step2Flat
noncomputable section

variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))

namespace AdaptedLaurent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : AdaptedLaurent F E)
    {α β : ℕ → E → Form E 1} {p : ℕ}
    (T : ∀ n, TubeFrame D.U (α n) (β n)) (N : ∀ n, D.Numerator (β n) p)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {K : Set E} (hK : IsCompact K) {N₀ : E → Form E p}
    (ho : ∀ j ∈ D.active, D.origin ∈ O j)
    (hN : TendstoUniformlyOn (fun n => (N n).N) N₀ atTop K)
    (hp : TendstoUniformlyOn (fun n z => b D.k (ψ n) * (T n).ε z) (fun _ => 1) atTop K)

def DiscCover (j : J) (K : Set E) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (P : D.Discs j Z),
    ∀ y ∈ K, ∃ x w, ‖w‖ ≤ P.radius ∧ P.disc x w = y

omit [FiniteDimensional ℝ E] in
include hψ hp in
theorem frame_moving {j : J} (hj : D.origin ∈ O j)
    {x : E} (hx : x ∈ K) {z : ℕ → E} (hz : ∀ n, z n ∈ K)
    (ht : Tendsto z atTop (𝓝 x)) {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) :
    Tendsto (fun n => ((D.localGauge s b hb (ψ (ν n)) (T (ν n))).frame j).ε (z n))
      atTop (𝓝 1) := by
  let G := fun n => D.localGauge s b hb (ψ (ν n)) (T (ν n))
  have hr : Tendsto (fun n => (G n).τ j) atTop (𝓝 1) :=
    (D.τ_limit s b hb T hj).comp (hψ.comp hν)
  have hc := CompactLimit.moving hp continuousOn_const hx hz ht hν
  have he (n) : ((G n).frame j).ε (z n) = ((G n).τ j)⁻¹ *
      (b D.k (ψ (ν n)) * (T (ν n)).ε (z n)) := by
    have hn : (G n).τ j ≠ 0 := norm_ne_zero_iff.mp (((G n).τ_norm j).trans_ne one_ne_zero)
    have hk : ((G n).frame D.k).ε (z n) = b D.k (ψ (ν n)) * (T (ν n)).ε (z n) := by
      rw [(G n).eval,(G n).self,inv_one,mul_one]
      rfl
    rw [← hk,(G n).transition j,inv_mul_cancel_left₀ hn]
  simpa only [inv_one,one_mul] using ((hr.inv₀ one_ne_zero).mul hc).congr'
    (Eventually.of_forall fun n => (he n).symm)

variable [LocallyCompactSpace Y]

theorem A_limit (hψ : Tendsto ψ atTop atTop) (hK : IsCompact K) (hs : K ⊆ D.V)
    (ho : ∀ j ∈ D.active, D.origin ∈ O j)
    (hN : TendstoUniformlyOn (fun n => (N n).N) N₀ atTop K)
    (hp : TendstoUniformlyOn (fun n z => b D.k (ψ n) * (T n).ε z) (fun _ => 1) atTop K) :
    TendstoUniformlyOn (fun n => (D.patch s b hb (ψ n) (T n) (N n)).A)
      (fun z => (D.w D.k (D.z z))⁻¹ • N₀ z) atTop K := by
  let P := fun n => D.patch s b hb (ψ n) (T n) (N n)
  let Ξ := fun z => (D.w D.k (D.z z))⁻¹ • N₀ z
  have hc := hN.continuousOn (Eventually.of_forall fun n =>
    (N n).smooth.continuousOn.mono (hs.trans D.sub)).frequently
  have hw : ContinuousOn (fun z => (D.w D.k (D.z z))⁻¹) K := by
    intro y hy
    exact (((D.eqn D.k y (D.sub (hs hy))).continuousAt.comp
      (D.smoothz.continuousOn.continuousAt (D.ho.mem_nhds (D.sub (hs hy))))).inv₀
        (D.away D.k _ (hs hy))).continuousWithinAt
  apply CompactLimit.uniform hK (hw.smul hc)
  intro x hx z hz ht ν hν
  have hzn : Tendsto z atTop (𝓝[K] x) := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hz⟩
  have hw' := (hw x hx).tendsto.comp hzn
  have hΞ : Tendsto (fun n => (P (ν n)).Ξ (z n)) atTop (𝓝 (Ξ x)) :=
    hw'.smul (CompactLimit.moving hN hc hx hz ht hν)
  have hsum := tendsto_finsetSum (f := fun j n => D.χ j (z n) • (P (ν n)).term j (z n))
    (a := fun j => D.χ j x • Ξ x) D.active (by
      intro j hj
      have hq : Tendsto (fun n => (P (ν n)).q j (z n)) atTop (𝓝 1) :=
        CompactLimit.moving (D.q_limit s b hb T N hj hK hs) continuousOn_const hx hz ht (hψ.comp hν)
      have he := D.frame_moving s b hb T hψ hp (ho j hj) hx hz ht hν
      have hχ := ((D.weight j hj).continuousOn.continuousAt
        (D.ho.mem_nhds (D.sub (hs hx)))).tendsto.comp ht
      apply hχ.smul
      have h := (hq.mul he).smul hΞ
      rw [one_mul,one_smul] at h
      exact h.congr' (Eventually.of_forall fun n => (P (ν n)).term_eq j (z n)))
  rw [← Finset.sum_smul,D.partition _ (hs hx),one_smul] at hsum
  exact hsum

omit [FiniteDimensional ℝ E] in
private theorem continuous_smul_right {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Continuous (fun q : (E →L[ℝ] ℝ) × W => q.1.smulRight q.2) :=
  ((StrongDual.smulRightL ℝ E W).continuous.comp continuous_fst).clm_apply continuous_snd

omit [FiniteDimensional ℝ E] in
private theorem symbol_zero {ξ : ℕ → E →L[ℝ] ℝ} {ξ₀ : E →L[ℝ] ℝ}
    {a : ℕ → Form E p} (hξ : Tendsto ξ atTop (𝓝 ξ₀))
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ANNS.ExteriorSymbol.wedge (ξ n) (a n)) atTop (𝓝 0) := by
  let G := fun p : (E →L[ℝ] ℝ) × Form E p => ANNS.ExteriorSymbol.wedge p.1 p.2
  have hc : Continuous G := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).continuous.comp
    (continuous_smul_right (W := Form E p))
  have h := (hc.tendsto (ξ₀,0)).comp (hξ.prodMk_nhds ha)
  have he : G (ξ₀,0) = 0 := (ANNS.ExteriorSymbol.wedgeCLM (F := ℂ) ξ₀ p).map_zero
  rw [he] at h
  exact h

theorem B_limit (hψ : Tendsto ψ atTop atTop) (hK : IsCompact K) (hs : K ⊆ D.U)
    (ho : ∀ j ∈ D.active, D.origin ∈ O j)
    (hN : TendstoUniformlyOn (fun n => (N n).N) N₀ atTop K)
    (hk : D.k ∈ D.active) (hd : ∀ j ∈ D.active, D.DiscCover j K) :
    TendstoUniformlyOn (fun n => (D.patch s b hb (ψ n) (T n) (N n)).B)
      (fun _ => 0) atTop K := by
  let P := fun n => D.patch s b hb (ψ n) (T n) (N n)
  have hc := hN.continuousOn (Eventually.of_forall fun n =>
    (N n).smooth.continuousOn.mono hs).frequently
  apply CompactLimit.uniform hK continuousOn_const
  intro x hx z hz ht ν hν
  have hn := CompactLimit.moving hN hc hx hz ht hν
  have hsum := tendsto_finsetSum (f := fun j n =>
      ANNS.ExteriorSymbol.wedge (fderiv ℝ (D.χ j) (z n)) ((P (ν n)).difference j (z n)))
    (a := fun _ => 0) D.active (by
      intro j hj
      obtain ⟨Z,tz,cz,F,hF⟩ := hd j hj
      have hr : Tendsto (fun n => (P (ν n)).r j (z n)) atTop (𝓝 0) :=
        CompactLimit.moving (F.r_limit s b hb T N hj hk (ho j hj) hF)
          continuousOn_const hx hz ht (hψ.comp hν)
      have he : Tendsto
          (fun n => -(P (ν n)).r j (z n) * ((P (ν n)).gauge.frame j).ε (z n))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [norm_mul,norm_neg,TubeFrame.unit_ε,mul_one,norm_zero] using hr.norm
      have hR : Tendsto (fun n => D.ratio j (D.z (z n))) atTop (𝓝 (D.ratio j (D.z x))) :=
        ((D.ratioHol j x (hs hx)).continuousAt.comp
          (D.smoothz.continuousOn.continuousAt (D.ho.mem_nhds (hs hx)))).tendsto.comp ht
      have hχ := (((D.weight j hj).fderiv_of_isOpen D.ho (by simp : ∞ + 1 ≤ ∞)).continuousOn.continuousAt (D.ho.mem_nhds (hs hx))).tendsto.comp ht
      apply symbol_zero hχ
      have h := he.smul (hR.smul hn)
      have h0 : (0 : ℂ) • (D.ratio j (D.z x) • N₀ x) = 0 := by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,zero_mul]
        rfl
      rw [h0] at h
      exact h.congr' (Eventually.of_forall fun n => (P (ν n)).difference_eq j (z n)))
  rw [Finset.sum_const_zero] at hsum
  exact hsum

end AdaptedLaurent
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.AdaptedLaurent.frame_moving
#print axioms KT3.LaurentFamily.AdaptedLaurent.A_limit
#print axioms KT3.LaurentFamily.AdaptedLaurent.B_limit
