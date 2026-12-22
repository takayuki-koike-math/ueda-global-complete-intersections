import K2InverseSeries
import LinearFirstDivisor

/-! # Realizing the first divisor from a bounded choice of radial coefficients -/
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
set_option maxHeartbeats 800000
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

open Descent Descent.Frame
theorem FlatNear.first_divisor {L : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec L ⊤} (h : FlatNear i L) : FirstDivisor i s := by
  obtain ⟨G,b,hb,ht⟩ := h
  refine ⟨G,b,fun p x => components s (b p) x 0,fun _ _ => 1,hb,?_,?_⟩
  · exact fun p x _ => ⟨analyticAt_const,one_ne_zero,(one_mul _).symm⟩
  intro p q x hx hy
  change ‖components s (b p) x 0‖ = ‖components s (b q) x 0‖
  rw [components_change s (b p) (b q) hx hy,Pi.smul_apply,smul_eq_mul,norm_mul,
    ht p q x hx hy,one_mul]

namespace Selection
variable [T2Space Y] {T : Opens X} (S : Selection D (n+1) T)
    (hi : ClosedEmbedding.Presentation i)
    {F : Coefficients S.base (Fin (r+1))}
    (hf : Formal A S.main.changes.coordinates F)
    (hr : ∀ j p, p ∈ S.inner j → ∀ d (w : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) w = c • w)
    (hb : ∃ C : ℝ, 1 ≤ C ∧ ∀ j p, p ∈ S.inner j → ∀ d a, ‖blocks F j p d a‖ ≤ C^(d+1))

include hf hr hb in
theorem k2_series (j : Fin S.count) :
    Tangent A (S.inner j) (seriesMap F j) ∧
    ∀ p, p ∈ S.inner j →
      (∀ m, Near (seriesMap F j) (truncated F m j) p m) ∧
      AnalyticAt ℂ (fun z : H (A.chart p).dim × H (r+1) =>
        seriesFactor F j ((A.chart p).e.symm z.1) z.2) ((A.chart p).e p,0) ∧
      seriesFactor F j p 0 = 1 ∧
      ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0),
        seriesMap F j z.1 z.2 = seriesFactor F j z.1 z.2 • z.2 ∧ seriesFactor F j z.1 z.2 ≠ 0 := by
  obtain ⟨M,hM,hbound⟩ := hb
  have h0 : 0 ≤ M := zero_le_one.trans hM
  have sub : S.inner j ≤ S.base j := fun _ hy => S.inside j (subset_closure hy)
  have hc' (y : Y) (hy : y ∈ S.inner j) (d : ℕ) (a : Entries (Fin (r+1)) d) :
      ‖blocks F j y d a‖ ≤ M^(d+1) := hbound j y hy d a
  have ha (p : Y) (hp : p ∈ S.inner j) : FactorHol A F j p :=
    seriesFactor_analytic hf.hol h0 sub hp hc'
  have near (p : Y) (hp : p ∈ S.inner j) :
      ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0), z.1 ∈ S.inner j ∧ z.2 ∈ smallVector M r :=
    (continuousAt_fst.eventually ((S.inner j).isOpen.eventually_mem hp)).and
      (continuousAt_snd.eventually ((smallVector_open M r).eventually_mem (smallVector_zero M r)))
  have he (p : Y) (hp : p ∈ S.inner j) :
      ∀ᶠ z : Y × H (r+1) in 𝓝 (p,0),
        seriesMap F j z.1 z.2 = seriesFactor F j z.1 z.2 • z.2 := by
    filter_upwards [near p hp] with z hz
    exact k2_factor h0 (hr j _ hz.1) (hc' _ hz.1) hz.2
  refine ⟨fun p hp => (ha p hp).tangent (he p hp),fun p hp =>
    ⟨?_,ha p hp,seriesFactor_zero F j p,(he p hp).and (ha p hp).unit⟩⟩
  intro m
  apply IsBigO.of_bound (2 * 2^r * (2*M)^(m+1))
  filter_upwards [near p hp] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact k2_tail h0 (hr j _ hz.1) (hc' _ hz.1) hz.2 m

variable [T2Space X] [CompactSpace Y]

include hi hf hr hb in
theorem k2_inverse : ∃ u, S.Realizes F u := by
  have ht (p : Y) : i.val.base p ∈ T := by
    have cov : iSup S.base = ⊤ := S.middle_cov
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show p ∈ iSup S.base by rw [cov]; trivial)
    exact S.domain_sub j ((S.domain_trace j p).mpr hj)
  have h := S.k2_series hf hr hb
  have hg : ∀ j, Tangent A (S.inner j) (seriesMap F j) := fun j => (h j).1
  obtain ⟨u,hu⟩ := inverse_system hg
  have hm (m : ℕ) : OfType A S.innerCover.changes.coordinates m u :=
    S.main.ofType_inverse S.inside hf hg hu (fun j y hy => ((h j).2 y hy).1 m)
  have he := S.innerCover.exact_of_types hi hm
  have hl := S.innerCover.inverse_unit (l := seriesFactor F) hg hu
    (fun j y hy => ((h j).2 y hy).2)
  refine ⟨u,hu,?_,hm,S.innerCover.linearized hi S.inner_cov ht he hl⟩
  intro j y hy
  exact (patch_identity (hg j) (hu j).1 hy
    (fun p hp => ((hu j).2 p hp).mono fun _ e => e.1)).and
    (patch_identity (hu j).1 (hg j) hy (fun p hp => ((hu j).2 p hp).mono fun _ e => e.2))

include hi hf hr hb in
theorem k2_flat : FlatNear i D.M := by
  obtain ⟨_,_,_,_,h⟩ := S.k2_inverse hi hf hr hb
  exact h.flat

include hi hf hr hb in
theorem k2_first : FirstDivisor i D.s :=
  (S.k2_flat hi hf hr hb).first_divisor

end Selection

end
end KT3.CI
#print axioms KT3.CI.FlatNear.first_divisor
#print axioms KT3.CI.Selection.k2_series
#print axioms KT3.CI.Selection.k2_inverse
#print axioms KT3.CI.Selection.k2_flat
#print axioms KT3.CI.Selection.k2_first
