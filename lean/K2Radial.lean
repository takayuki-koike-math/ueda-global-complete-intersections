import K2Tower
import K2RadialContact

/-! # Vanishing of transverse components after fixing the resonant constants -/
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
set_option maxHeartbeats 1800000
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


open KT3.FlatPicard
open KT3.SerreRestriction.StepTwo.ProductCover (jet_vanish)
open Radial
variable [CompactSpace Y] [ConnectedSpace Y] {d m : ℕ} {j₀ : J} {p₀ : Y}

theorem K2.jet_vanish_centered (cov : iSup U = ⊤) {N : Edges U Torus}
    (cl : Cech.Closed N) (f : J → Y → ℂ) (hf : Hol A U f)
    (ht : ∀ j k p, p ∈ U j → p ∈ U k → transition N j k p ^ (d+1) * f j p = f k p)
    (hj₀ : p₀ ∈ U j₀) (hc : K2.Resonant cov cl d → f j₀ p₀ = 0) :
    ∀ j p, p ∈ U j → f j p = 0 := by
  by_cases h : K2.Resonant cov cl d
  · have cv : ∀ p, ∃ j, p ∈ U j := fun p => Opens.mem_iSup.mp (by rw [cov]; trivial)
    obtain ⟨C,_,est⟩ := anchored A cv
    have hr : Residual U (transition (negative N (d+1))) f 0 := by
      intro j k p hj hk
      rw [negative_transition,inv_pow,← ht j k p hj hk,
        inv_mul_cancel_left₀ (pow_ne_zero _ (transition_ne N j k p)),sub_self,norm_zero]
    intro j p hp
    have he := est _ _ _ (unitary _) hf le_rfl hr ⟨j₀,p₀,hj₀,hc h⟩ j p hp
    rw [mul_zero] at he
    exact norm_le_zero_iff.mp he
  exact jet_vanish cov N cl h f hf ht

namespace Cover
variable (P : Cover D n U) (cov : iSup U = ⊤) {F : Coefficients U (Fin (r+1))}
    (hf : Formal A P.changes.coordinates F) (hj₀ : p₀ ∈ U j₀)
    (hc : K2.Centered cov (P.coherent cov).closed j₀ p₀ F)

include hf hj₀ hc in
theorem k2_planes (L : H (r+1) →L[ℂ] ℂ) (d : ℕ) :
    (∀ j p, p ∈ U j → ∀ b, L b = 0 → L (Term (blocks F j p d) b) = 0) ∧
    (∀ m, d < m → ∀ u, OfType A P.changes.coordinates m u →
      Inverse A U (truncated F m) u →
      ∀ j p, p ∈ U j → ∀ b, L b = 0 → L (Term (coeffAt (u j) p d) b) = 0) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hforward (m : ℕ) (hd : d < m) (u : System J (Fin (r+1)) Y)
        (hu : OfType A P.changes.coordinates m u) (hi : Inverse A U (truncated F m) u)
        (j : J) (p : Y) (hj : p ∈ U j) (b : H (r+1)) (hb : L b = 0) :
        L (Term (coeffAt (u j) p d) b) = 0 := by
      have prev (l : J) (y : Y) (hy : y ∈ U l) (e : ℕ) (he : e < d) :=
        (ih e he).2 m (he.trans hd) u hu hi l y hy
      refine K2.jet_vanish_centered (A := A) (d := d) cov (P.coherent cov).closed
        (fun l y => L (Term (coeffAt (u l) y d) b))
        (fun l _ hl => term_good L (hu.tangent l) hl d b)
        (fun l k y hl hk => P.forward_transition (hu.lower hd) L prev hl hk b hb)
        hj₀ ?_ j p hj
      intro hres
      refine forward_term L hf.hol (hu.tangent j₀) hj₀ hd (((hi j₀).2 p₀ hj₀).mono
        fun _ h => h.2) ?_ (prev j₀ p₀ hj₀) b hb
      intro e he v hv
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with he'|rfl
      · exact (ih e he').1 j₀ p₀ hj₀ v hv
      rw [hc _ hres]
      have hz : Term (0 : Entries (Fin (r+1)) e → ℂ) v = 0 := by
        funext a
        simp [Term,homogeneous,block,coeff]
      rw [hz,map_zero]
    refine ⟨?_,hforward⟩
    intro j p hj b hb
    obtain ⟨u,hu,hi⟩ := hf.stage (d+1)
    refine inverse_term (d := d) L (hu.tangent j) hj (blocks F j p)
      (tangent_slice (trunc_tangent hf.hol (d+1) j) hj)
      (((hi j).2 p hj).mono fun _ he => he.1) ?_ (fun e he => (ih e he).1 j p hj) b hb
    intro e he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with he'|rfl
    · exact (ih e he').2 _ he u hu hi j p hj
    exact hforward _ he u hu hi j p hj

include hf hj₀ hc in
theorem k2_radial (j : J) (p : Y) (hj : p ∈ U j) (d : ℕ) (w : H (r+1)) :
    ∃ c : ℂ, Term (blocks F j p d) w = c • w := by
  have hz := fun L => (P.k2_planes cov hf hj₀ hc L d).1 j p hj w
  by_cases hw : w = 0
  · refine ⟨0,?_⟩
    rw [zero_smul]
    funext a
    exact hz (ContinuousLinearMap.proj a) (by rw [hw,map_zero])
  obtain ⟨c,hc'⟩ := Function.ne_iff.mp hw
  change w c ≠ 0 at hc'
  refine ⟨Term (blocks F j p d) w c / w c,?_⟩
  funext a
  have he : Term (blocks F j p d) w a = w a / w c * Term (blocks F j p d) w c :=
    sub_eq_zero.mp (hz (ContinuousLinearMap.proj a - (w a / w c) • ContinuousLinearMap.proj c)
      (sub_eq_zero.mpr (div_mul_cancel₀ _ hc').symm))
  rw [he,Pi.smul_apply,smul_eq_mul]
  ring

end Cover

end
end KT3.CI
#print axioms KT3.CI.K2.jet_vanish_centered
#print axioms KT3.CI.Cover.k2_planes
#print axioms KT3.CI.Cover.k2_radial
