import SliceRadialForward
import SliceRadialInverse

/-! # The hyperplane and ray identities for the formal corrections

The formal coefficients used on a slice are evaluated in a fixed
direction. No extra radiality hypothesis is required. The inverse
identity is pointwise wherever only the zero input maps to zero.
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


/-- Evaluation on a ray, in the indexing used in Lemma 2.4. -/
theorem truncated_ray (F : Coefficients U (Fin (r+1))) (m : ℕ) (j : J) (p : Y)
    (b : H (r+1)) (z : ℂ) (a : Fin (r+1)) :
    truncated F m j p (z • b) a = z * b a +
      ∑ d ∈ Finset.range m, Term (blocks F j p d) b a * z^(d+2) := by
  rw [truncated,part_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  change Term (blocks F j p d) (z • b) a = _
  rw [term_scale,Pi.smul_apply,smul_eq_mul,mul_comm]

namespace Cover
variable [CompactSpace Y] [ConnectedSpace Y] (P : Cover D n U)
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv)
    {F : Coefficients U (Fin (r+1))} (hF : Formal A P.changes.coordinates F)

include cov nt hF

theorem term_zero (L : H (r+1) →L[ℂ] ℂ) (d : ℕ) (hj : p ∈ U j) :
    ∀ b, L b = 0 → L (Term (blocks F j p d) b) = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨u,hu,hi⟩ := hF.stage (d+1)
    exact inverse_term (d := d) L (hu.tangent j) hj (blocks F j p)
      (tangent_slice (trunc_tangent hF.hol (d+1) j) hj)
      (((hi j).2 p hj).mono fun _ he => he.1)
      (fun e he => P.forward_zero cov nt hu L e he j p hj) ih

theorem truncated_zero (L : H (r+1) →L[ℂ] ℂ) (m : ℕ) (hj : p ∈ U j)
    (b : H (r+1)) (hb : L b = 0) : L (truncated F m j p b) = 0 :=
  part_zero L (blocks F j p) (fun d _ => P.term_zero cov nt hF L d hj) b hb

theorem term_linear (d : ℕ) (hj : p ∈ U j) (b : H (r+1)) (a c : Fin (r+1)) (t : ℂ)
    (he : b a = t * b c) : Term (blocks F j p d) b a = t * Term (blocks F j p d) b c :=
  sub_eq_zero.mp (P.term_zero cov nt hF
    (ContinuousLinearMap.proj a - t • ContinuousLinearMap.proj c) d hj b (sub_eq_zero.mpr he))

theorem truncated_linear (m : ℕ) (hj : p ∈ U j) (b : H (r+1)) (a c : Fin (r+1)) (t : ℂ)
    (he : b a = t * b c) :
    truncated F m j p b a = t * truncated F m j p b c :=
  sub_eq_zero.mp (P.truncated_zero cov nt hF
    (ContinuousLinearMap.proj a - t • ContinuousLinearMap.proj c) m hj b (sub_eq_zero.mpr he))

/-- The scalar is allowed to vanish away from the zero section. -/
theorem truncated_smul (m : ℕ) (hj : p ∈ U j) (b : H (r+1)) :
    ∃ s : ℂ, truncated F m j p b = s • b := by
  by_cases hb : b = 0
  · rw [hb]
    exact ⟨1,((trunc_tangent hF.hol m j p hj).2.1).trans (one_smul _ _).symm⟩
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hb
  change b c ≠ 0 at hc
  refine ⟨truncated F m j p b c / b c,?_⟩
  funext a
  rw [P.truncated_linear cov nt hF m hj b a c (b a / b c) (div_mul_cancel₀ _ hc).symm,
    Pi.smul_apply,smul_eq_mul]
  ring

/-- Apply to an actual local inverse b=u(x), using the zero-set property
on the chosen neighborhood. This implication has no smallness condition. -/
theorem inverse_linear (m : ℕ) (hj : p ∈ U j) (b : H (r+1)) (a c : Fin (r+1)) (t : ℂ)
    (hz : truncated F m j p b = 0 → b = 0)
    (he : truncated F m j p b a = t * truncated F m j p b c) :
    b a = t * b c := by
  obtain ⟨s,hs⟩ := P.truncated_smul cov nt hF m hj b
  by_cases h : s = 0
  · rw [h,zero_smul] at hs
    simp only [hz hs,Pi.zero_apply,mul_zero]
  rw [hs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm t] at he
  exact mul_left_cancel₀ h he

end Cover
end
end KT3.CI

#print axioms KT3.CI.truncated_ray
#print axioms KT3.CI.Cover.term_zero
#print axioms KT3.CI.Cover.truncated_zero
#print axioms KT3.CI.Cover.term_linear
#print axioms KT3.CI.Cover.truncated_linear
#print axioms KT3.CI.Cover.truncated_smul
#print axioms KT3.CI.Cover.inverse_linear
