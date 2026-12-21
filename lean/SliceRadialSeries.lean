import SliceRadialBaire

/-! # Normal convergence on the product charts

The same radius works for the scalar factor and the vector tail.
The directional exponential constants need not be uniform in v.
-/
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

open KT3.JetEquations
open KT3.SerreRestriction.StepTwo.ProductCover (jet_vanish)
open Radial
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n d m : ℕ}
    {D : LineAtlas i (r+1)} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y}

open ANNS.ChapterIII.PowerSeries

def NormalOn {I E : Type} [NormedAddCommGroup E] (t : ℝ)
    (f : ℕ → I × H (r+1) → E) : Prop :=
  (∀ p, ‖p.2‖ ≤ t → Summable (fun d => ‖f d p‖)) ∧
    TendstoUniformlyOn (fun T : Finset ℕ => fun p => ∑ d ∈ T, f d p)
      (fun p => ∑' d, f d p) atTop {p | ‖p.2‖ ≤ t}

theorem normal_of_geometric {I E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {t q : ℝ} (hq : 0 ≤ q) (hs : q < 1) {f : ℕ → I × H (r+1) → E}
    (h : ∀ d p, ‖p.2‖ ≤ t → ‖f d p‖ ≤ q^(d+1)) : NormalOn t f := by
  have hm : Summable (fun d : ℕ => q^(d+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq hs)
  refine ⟨fun p hp => ?_,tendstoUniformlyOn_tsum hm h⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => h d p hp) hm

namespace Cover
variable [CompactSpace Y] [ConnectedSpace Y] (P : Cover D n U)
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv)
    {F : Coefficients U (Fin (r+1))} (hF : Formal A P.changes.coordinates F)

include cov nt hF

theorem slice_convergence {I : Type} (j : I → J) (y : I → Y) (hy : ∀ w, y w ∈ U (j w))
    {Ω : Set (H r)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (h : ∀ v ∈ Ω, ∃ M : ℝ, 1 ≤ M ∧ ∀ w d, ‖sliceCoeff F (j w) (y w) v d‖ ≤ M^(d+1)) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ w d (a : Entries (Fin (r+1)) d), ‖blocks F (j w) (y w) d a‖ ≤ B^(d+1)) ∧
      ∀ t : ℝ, 0 < t → B*t < 1 →
        NormalOn t (fun d (p : I × H (r+1)) =>
          block (scalarCoeffs F (j p.1) (y p.1)) (d+1) (WithLp.toLp 2 p.2)) ∧
        NormalOn t (fun d (p : I × H (r+1)) =>
          Term (blocks F (j p.1) (y p.1) d) p.2) := by
  obtain ⟨B,hB,hb,hc⟩ := P.slice_uniform cov nt hF j y hy ho hne h
  refine ⟨B,hB,hc,?_⟩
  intro t ht hs
  have hq : 0 ≤ B*t := mul_nonneg (zero_le_one.trans hB) ht.le
  have h₁ (d : ℕ) (p : I × H (r+1)) (hp : ‖p.2‖ ≤ t) :
      ‖block (scalarCoeffs F (j p.1) (y p.1)) (d+1) (WithLp.toLp 2 p.2)‖ ≤ (B*t)^(d+1) := by
    let x := WithLp.toLp 2 p.2
    have hr : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have hx : (t:ℂ)⁻¹ • x ∈ closedPolydisc (fun _ : Fin (r+1) => 1) := by
      intro a
      change ‖(t:ℂ)⁻¹ * p.2 a‖ ≤ 1
      rw [norm_mul,norm_inv,hr,inv_mul_le_iff₀ ht,mul_one]
      exact (norm_le_pi_norm _ _).trans hp
    have hu := hb p.1 d _ hx
    rw [block_smul,norm_mul,norm_pow,norm_inv,hr,inv_pow,inv_mul_le_iff₀ (pow_pos ht _)] at hu
    rw [mul_comm B t,mul_pow]
    exact hu
  refine ⟨normal_of_geometric hq hs h₁,normal_of_geometric hq hs ?_⟩
  intro d p hp
  rw [P.common_factor cov nt hF d (hy p.1),norm_smul,← scalar_block]
  have ht' : t ≤ 1 := (le_mul_of_one_le_left ht.le hB).trans hs.le
  exact (mul_le_of_le_one_right (norm_nonneg _) (hp.trans ht')).trans (h₁ d p hp)

end Cover
end
end KT3.CI

#print axioms KT3.CI.normal_of_geometric
#print axioms KT3.CI.Cover.slice_convergence
