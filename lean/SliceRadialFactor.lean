import SliceRadial
import SliceRadialDivision

/-! # The polynomial common factor of Section 2

The first component divided by the first coordinate gives all components
at once. In particular its coefficients on the base are extracted from
the existing holomorphic family without any pointwise choices.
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

def commonCoeff (F : Coefficients U (Fin (r+1))) (j : J) (p : Y)
    (d : ℕ) (k : Fin (r+1) → ℕ) : ℂ :=
  coeff (blocks F j p d) 0 (k + bump 0)

theorem commonCoeff_good {F : Coefficients U (Fin (r+1))} (h : Holomorphic A F)
    (hj : p ∈ U j) (d : ℕ) (k : Fin (r+1) → ℕ) (hk : k ∈ indices _ (d+1)) :
    A.Good (fun y => commonCoeff F j y d k) p := by
  simp only [commonCoeff,coeff,dite_eq_left (shift_mem 0 hk)]
  exact h j p hj d (0,⟨_,shift_mem 0 hk⟩)

namespace Cover
variable [CompactSpace Y] [ConnectedSpace Y] (P : Cover D n U)
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv)
    {F : Coefficients U (Fin (r+1))} (hF : Formal A P.changes.coordinates F)

include cov nt hF

theorem common_factor (d : ℕ) (hj : p ∈ U j) (b : H (r+1)) :
    Term (blocks F j p d) b =
      block (commonCoeff F j p d) (d+1) (WithLp.toLp 2 b) • b := by
  let Q := blocks F j p d
  have first (v : H (r+1)) : Term Q v 0 =
      block (commonCoeff F j p d) (d+1) (WithLp.toLp 2 v) * v 0 := by
    have hz : Term Q (wipe 0 v) 0 = 0 := P.term_zero cov nt hF
      (ContinuousLinearMap.proj 0) d hj _ (show wipe 0 v 0 = 0 from ite_eq_left rfl)
    have he := shift_diff (coeff Q 0) (d+1) 0 v
    change Term Q v 0 - Term Q (wipe 0 v) 0 = _ at he
    rwa [hz,sub_zero] at he
  funext a
  apply extend_off 0 (f := fun v => Term Q v a)
    (g := fun v => block (commonCoeff F j p d) (d+1) (WithLp.toLp 2 v) * v a)
    (block_continuous _ _) ((block_continuous _ _).mul (continuous_apply a)) _ b
  intro v hv
  have he := P.term_linear cov nt hF d hj v a 0 (v a / v 0) (div_mul_cancel₀ _ hv).symm
  change Term Q v a = _ * Term Q v 0 at he
  rw [he,first]
  field_simp

theorem common_truncated (m : ℕ) (hj : p ∈ U j) (b : H (r+1)) :
    truncated F m j p b = (1 + ∑ d ∈ Finset.range m,
      block (commonCoeff F j p d) (d+1) (WithLp.toLp 2 b)) • b := by
  funext a
  rw [truncated,part_apply,Pi.smul_apply,smul_eq_mul,add_mul,one_mul,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun d _ => congrFun (P.common_factor cov nt hF d hj b) a

end Cover
end
end KT3.CI

#print axioms KT3.CI.commonCoeff_good
#print axioms KT3.CI.Cover.common_factor
#print axioms KT3.CI.Cover.common_truncated
