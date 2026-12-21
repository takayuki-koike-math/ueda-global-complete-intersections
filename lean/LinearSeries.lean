import LinearSeriesAnalytic

/-! # Uniform estimates for the tails of the factor series -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open JetEquations ANNS.ChapterIII.PowerSeries


variable {F : Coefficients U (Fin (r+1))} {M : ℝ} {w : H (r+1)}

theorem factor_summable (hM : 0 ≤ M)
    (hc : ∀ d a, ‖blocks F j p d a‖ ≤ M^(d+1)) (hw : w ∈ smallVector M r) :
    Summable (fun d => factorTerm F j p d w) :=
  (factor_geometric r).of_norm_bounded (fun d => factorTerm_geometric hM (hc d) hw)

theorem factor_tail (hM : 0 ≤ M)
    (hc : ∀ d a, ‖blocks F j p d a‖ ≤ M^(d+1)) (hw : w ∈ smallVector M r) (m : ℕ) :
    ‖∑' k, factorTerm F j p (k+m) w‖ ≤
      2 * 2^r * (2*M)^(m+1) * ‖w‖^(m+1) := by
  let C := 2^r * (2*M*‖w‖)^(m+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (k : ℕ) : ‖factorTerm F j p (k+m) w‖ ≤ C * (1/2:ℝ)^k := by
    refine (factorTerm_sup F hM (hc (k+m)) w).trans ?_
    rw [show k+m+1 = m+1+k by omega,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt hw) k) hC
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
  have hs := hg.summable.of_norm_bounded hb
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hb hg.summable).trans_eq ?_)
  rw [hg.tsum_eq]
  unfold C
  rw [mul_pow (2*M)]
  ring

namespace Cover
variable [CompactSpace Y] [ConnectedSpace Y] (P : Cover D n U) (cov : iSup U = ⊤)
    (nt : NonTorsion i D.inv) (hf : Formal A P.changes.coordinates F)

include cov nt hf

theorem series_factor (hM : 0 ≤ M) (hp : p ∈ U j)
    (hc : ∀ d a, ‖blocks F j p d a‖ ≤ M^(d+1)) (hw : w ∈ smallVector M r) :
    seriesMap F j p w = seriesFactor F j p w • w := by
  have h := (factor_summable hM hc hw).hasSum.smul_const w
  rw [seriesMap,seriesFactor,add_smul,one_smul,← h.tsum_eq]
  refine congrArg (w + ·) (tsum_congr fun d => ?_)
  exact P.common_factor cov nt hf d hp w

theorem series_tail (hM : 0 ≤ M) (hp : p ∈ U j)
    (hc : ∀ d a, ‖blocks F j p d a‖ ≤ M^(d+1)) (hw : w ∈ smallVector M r) (m : ℕ) :
    ‖seriesMap F j p w - truncated F m j p w‖ ≤
      2 * 2^r * (2*M)^(m+1) * ‖w‖^(m+2) := by
  have he : truncated F m j p w =
      (1 + ∑ d ∈ Finset.range m, factorTerm F j p d w) • w :=
    P.common_truncated cov nt hf m hp w
  rw [P.series_factor cov nt hf hM hp hc hw,he,← sub_smul,seriesFactor,
    ← (factor_summable hM hc hw).sum_add_tsum_nat_add m,add_sub_add_left_eq_sub,
    add_sub_cancel_left,norm_smul]
  exact (mul_le_mul_of_nonneg_right (factor_tail hM hc hw m) (norm_nonneg _)).trans_eq
    (by rw [pow_succ ‖w‖ (m+1),mul_assoc])

end Cover
abbrev FactorHol (A : Atlas Y) (F : Coefficients U (Fin (r+1))) (j : J) (p : Y) :=
  AnalyticAt ℂ (fun z : H (A.chart p).dim × H (r+1) =>
    seriesFactor F j ((A.chart p).e.symm z.1) z.2) ((A.chart p).e p,0)

theorem FactorHol.unit (ha : FactorHol A F j p) :
    ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0), seriesFactor F j z.1 z.2 ≠ 0 := by
  let c := (A.chart p).e
  have ht : Tendsto (fun z : Y × H (r+1) => (c z.1,z.2))
      (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt (A.mem p)).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  have hn := ha.continuousAt.eventually_ne
    (show seriesFactor F j (c.symm (c p)) 0 ≠ 0 by rw [seriesFactor_zero]; exact one_ne_zero)
  filter_upwards [ht.eventually hn,
    continuousAt_fst.eventually (c.open_source.eventually_mem (A.mem p))] with z h h'
  change seriesFactor F j (c.symm (c z.1)) z.2 ≠ 0 at h
  rwa [c.left_inv h'] at h

theorem FactorHol.tangent (ha : FactorHol A F j p)
    (he : ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0),
      seriesMap F j z.1 z.2 = seriesFactor F j z.1 z.2 • z.2) :
    VectorJet.Regular A (seriesMap F j) p ∧ seriesMap F j p 0 = 0 ∧
      HasFDerivAt (seriesMap F j p) (ContinuousLinearMap.id ℂ (H (r+1))) 0 := by
  let c := (A.chart p).e
  have ht : Tendsto (fun z : H (A.chart p).dim × H (r+1) => (c.symm z.1,z.2))
      (𝓝 (c p,0)) (𝓝 (p,0)) :=
    ((c.tendsto_symm (A.mem p)).comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  refine ⟨(ha.smul analyticAt_snd).congr ?_,?_,?_⟩
  · filter_upwards [ht.eventually he] with z hz using hz.symm
  · exact he.self_of_nhds.trans (smul_zero _)
  · have hg : AnalyticAt ℂ (seriesFactor F j p) 0 := by
      have hh := ha.comp_of_eq (f := fun z : H (r+1) => (c p,z))
        (analyticAt_const.prod analyticAt_id) rfl
      change AnalyticAt ℂ (seriesFactor F j (c.symm (c p))) 0 at hh
      rwa [c.left_inv (A.mem p)] at hh
    have hd := hg.differentiableAt.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℂ) (0 : H (r+1)))
    have h' : Tendsto (fun z : H (r+1) => (p,z)) (𝓝 0) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have he' : seriesMap F j p =ᶠ[𝓝 0] seriesFactor F j p • id :=
      h'.eventually he
    have eq : seriesFactor F j p 0 • ContinuousLinearMap.id ℂ (H (r+1)) +
        (fderiv ℂ (seriesFactor F j p) 0).smulRight (id 0) =
        ContinuousLinearMap.id ℂ (H (r+1)) := by
      ext w l
      simp [seriesFactor_zero]
    rw [eq] at hd
    exact hd.congr_of_eventuallyEq he'

namespace Selection
variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {T : Opens X}
    (S : Selection D (n+1) T) {F : Coefficients S.base (Fin (r+1))}

theorem series_data (hi : ClosedEmbedding.Presentation i)
    (nt : NonTorsion i D.inv) (hf : S.main.Equations F) (hc : S.Converges F)
    (j : Fin S.count) :
    Tangent A (S.inner j) (seriesMap F j) ∧
    ∀ p, p ∈ S.inner j →
      (∀ m, Near (seriesMap F j) (truncated F m j) p m) ∧
      AnalyticAt ℂ (fun z : H (A.chart p).dim × H (r+1) =>
        seriesFactor F j ((A.chart p).e.symm z.1) z.2) ((A.chart p).e p,0) ∧
      seriesFactor F j p 0 = 1 ∧
      ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0),
        seriesMap F j z.1 z.2 = seriesFactor F j z.1 z.2 • z.2 ∧ seriesFactor F j z.1 z.2 ≠ 0 := by
  obtain ⟨M,hM,hbound,_⟩ := hc
  have h0 : 0 ≤ M := zero_le_one.trans hM
  have hh := S.main.formal_of_equations hi hf
  have sub : S.inner j ≤ S.base j := fun _ hy => S.inside j (subset_closure hy)
  have hc' (y : Y) (hy : y ∈ S.inner j) (d : ℕ) (a : Entries (Fin (r+1)) d) :
      ‖blocks F j y d a‖ ≤ M^(d+1) := hbound ⟨j,⟨y,subset_closure hy⟩⟩ d a
  have ha (p : Y) (hp : p ∈ S.inner j) : FactorHol A F j p :=
    seriesFactor_analytic hf.1 h0 sub hp hc'
  have near (p : Y) (hp : p ∈ S.inner j) :
      ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0), z.1 ∈ S.inner j ∧ z.2 ∈ smallVector M r :=
    (continuousAt_fst.eventually ((S.inner j).isOpen.eventually_mem hp)).and
      (continuousAt_snd.eventually ((smallVector_open M r).eventually_mem (smallVector_zero M r)))
  have he (p : Y) (hp : p ∈ S.inner j) :
      ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0),
        seriesMap F j z.1 z.2 = seriesFactor F j z.1 z.2 • z.2 := by
    filter_upwards [near p hp] with z hz
    exact S.main.series_factor S.middle_cov nt hh h0 (sub hz.1) (hc' _ hz.1) hz.2
  refine ⟨fun p hp => (ha p hp).tangent (he p hp),fun p hp =>
    ⟨?_,ha p hp,seriesFactor_zero F j p,(he p hp).and (ha p hp).unit⟩⟩
  intro m
  apply IsBigO.of_bound (2 * 2^r * (2*M)^(m+1))
  filter_upwards [near p hp] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact S.main.series_tail S.middle_cov nt hh h0 (sub hz.1) (hc' _ hz.1) hz.2 m

end Selection

end
end KT3.CI
#print axioms KT3.CI.FactorHol.unit
#print axioms KT3.CI.FactorHol.tangent
#print axioms KT3.CI.Selection.series_data
#print axioms KT3.CI.factor_summable
#print axioms KT3.CI.factor_tail
#print axioms KT3.CI.Cover.series_factor
#print axioms KT3.CI.Cover.series_tail
