import SliceRadialBounds
import Directions

/-! # The directional estimate on the actual coefficients of Section 3

The affine chart of directions is lifted to an open cone in the normal
space. ANNS homogeneous blocks and the bound proved in Directions then
give a single estimate for all degrees, components, and base points.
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

theorem affine_uniform {I : Type} {Ω : Set (H r)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    {c : I → (Fin (r+1) → ℕ) → ℂ}
    (h : ∀ v ∈ Ω, ∃ M : ℝ, 1 ≤ M ∧ ∀ j (d : ℕ),
      ‖block (c j) (d+1) (WithLp.toLp 2 (ray v))‖ ≤ M^(d+1)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j (d : ℕ), ∀ x ∈ closedPolydisc (fun _ : Fin (r+1) => 1),
      ‖block (c j) (d+1) x‖ ≤ B^(d+1) := by
  let ratio (x : W (Fin (r+1))) (a : Fin r) := x a.succ / x 0
  let S := {x : W (Fin (r+1)) | x 0 ≠ 0 ∧ ratio x ∈ Ω}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hc : ContinuousAt ratio x := continuousAt_pi.mpr fun a =>
      (show ContinuousAt (fun y : W (Fin (r+1)) => y a.succ) x by fun_prop).div
        (by fun_prop) hx.1
    have h₀ : ContinuousAt (fun y : W (Fin (r+1)) => y 0) x := by fun_prop
    have h₁ : {y : W (Fin (r+1)) | y 0 ≠ 0} ∈ 𝓝 x :=
      h₀ (show {z : ℂ | z ≠ 0} ∈ 𝓝 (x 0) from isOpen_ne.mem_nhds hx.1)
    exact inter_mem h₁ (hc (ho.mem_nhds hx.2))
  obtain ⟨v,hv⟩ := hne
  have hp : S.Nonempty := by
    refine ⟨WithLp.toLp 2 (ray v),?_,?_⟩
    · change ray v 0 ≠ 0
      simp
    · have he : ratio (WithLp.toLp 2 (ray v)) = v := by
        funext a
        change ray v a.succ / ray v 0 = _
        simp
      rwa [he]
  apply Directions.uniform_blocks hs hp
  intro x hx
  obtain ⟨M,hM,hb⟩ := h (ratio x) hx.2
  have he : x = x 0 • WithLp.toLp 2 (ray (ratio x)) := by
    ext a
    change x a = x 0 * ray (ratio x) a
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [ray_zero,mul_one]
    · simp only [ray_succ,ratio,mul_div_cancel₀ _ hx.1]
  refine ⟨max 1 (‖x 0‖ * M),le_max_left _ _,?_⟩
  intro j d
  calc
    _ = ‖x 0‖^(d+1) * ‖block (c j) (d+1) (WithLp.toLp 2 (ray (ratio x)))‖ := by
      conv => lhs; rw [he,block_smul,norm_mul,norm_pow]
    _ ≤ (‖x 0‖ * M)^(d+1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hb j d) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (zero_le_one.trans hM))
      (le_max_right _ _) _

namespace Cover
variable [CompactSpace Y] [ConnectedSpace Y] (P : Cover D n U)
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv)
    {F : Coefficients U (Fin (r+1))} (hF : Formal A P.changes.coordinates F)

include cov nt hF

/-- The parameter I can include the chart and any point in its inner closure. -/
theorem slice_uniform {I : Type} (j : I → J) (y : I → Y) (hy : ∀ w, y w ∈ U (j w))
    {Ω : Set (H r)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (h : ∀ v ∈ Ω, ∃ M : ℝ, 1 ≤ M ∧ ∀ w d, ‖sliceCoeff F (j w) (y w) v d‖ ≤ M^(d+1)) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ w d, ∀ x ∈ closedPolydisc (fun _ : Fin (r+1) => 1),
        ‖block (scalarCoeffs F (j w) (y w)) (d+1) x‖ ≤ B^(d+1)) ∧
      ∀ w d (a : Entries (Fin (r+1)) d), ‖blocks F (j w) (y w) d a‖ ≤ B^(d+1) := by
  have hb := affine_uniform (c := fun w => scalarCoeffs F (j w) (y w)) ho hne (by
    intro v hv
    obtain ⟨M,hM,hh⟩ := h v hv
    exact ⟨M,hM,fun w d => (P.sliceCoeff_block cov nt hF (hy w) v d) ▸ hh w d⟩)
  obtain ⟨B,hB,hh⟩ := hb
  refine ⟨B,hB,hh,?_⟩
  rintro w d ⟨l,a,ha⟩
  have ht := Directions.component_coefficient (hh w d) l
    (P.component_block cov nt hF (hy w) d l) a (mem_indices.mp ha)
  simpa only [coeff,dite_eq_left ha] using ht

end Cover
end
end KT3.CI
#print axioms KT3.CI.affine_uniform
#print axioms KT3.CI.Cover.slice_uniform
