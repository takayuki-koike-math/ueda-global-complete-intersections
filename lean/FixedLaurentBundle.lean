import FixedLaurentSections
import Proposition41Bundles

/-! # Applying the bundle estimate to the prescribed poles and constant terms -/
open CategoryTheory Filter TopologicalSpace Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open scoped Topology Classical
open KT3.IdealSequence KT3.Leading
noncomputable section
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1450000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)

attribute [local instance] OrderedCech.has_ext
open AnalyticGeometry.Potentials.FlatLines HolBundle
variable {cov : iSup O = ⊤} {L : HolBundle.Object A 1}

open KT3.LaurentFamily

/-- The inner universal quantifier of the bundle version of Proposition 4.1. -/
def BundleBound (cov : iSup O = ⊤) (C ρ : ℝ) : Prop :=
  ∀ (L : HolBundle.Object A 1), HasFlatStructure L →
    ∀ (hn : ¬ Isomorphic L (Line.trivial A)) (D : P.UnitLift cov L)
      (m : ℕ) (hm : 0 < m) (s : D.Sections m) (ho : D.Matches m s),
      let F := D.framed hn m hm s ho
      Supremum.Estimate C F.datum.constantNorm (F.datum.principalNorm ρ)

theorem bundleEstimate_iff {q : ℕ} (Q : ProductCover i O (q+1)) (ρ₀ : ℝ) :
    BundleEstimate Q cov ρ₀ ↔ ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ Q.BundleBound cov C ρ :=
  Iff.rfl

namespace UnitLift
variable {P}
variable (D : P.UnitLift cov L)

theorem fixed_bound {C ρ : ℝ} (h : P.BundleBound cov C ρ) (hC : 0 < C)
    (hL : HasFlatStructure L) (hn : ¬ Isomorphic L (Line.trivial A)) (e : Edges O Torus)
    (ht : ∀ j k p, p ∈ O j → p ∈ O k → ∀ᶠ x in 𝓝 (show X from i.val.base p),
      D.tau j k x = transition e j k p)
    {m : ℕ} (hm : 0 < m) (a : ℕ → J → Y → ℂ) (ha : ∀ l ≤ m, Hol A O (a l))
    (ho : ∀ j k p, p ∈ O j → p ∈ O k →
      (fun x => transition e j k p * value m a k (P.projectBase k x) (P.w k x) -
        value m a j (P.projectBase j x) (P.w j x))
        =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j)
    {M : ℝ} (hM : 0 ≤ M) (hb : CircleBound O m a ρ M) :
    ∀ j p, p ∈ O j → ‖a 0 j p‖ ≤ C * M := by
  let s := D.fixedSection a ha
  have hs := D.fixed_matches a ha e ht ho
  let F := (D.framed hn m hm s hs).datum
  have eq (l : ℕ) (hl : l ≤ m) (j : J) (p : Y) (hp : p ∈ O j) :
      F.coeff l j p = a l j p := D.fixed_read a ha hn hm hs hl hp
  have hcir : CircleBound O F.ν F.coeff ρ M := by
    intro j p hp w hw
    have he : KT3.PrincipalPart.part m (fun l => F.coeff (l+1) j p) w =
        KT3.PrincipalPart.part m (fun l => a (l+1) j p) w :=
      Finset.sum_congr rfl fun l hl =>
        congrArg (· * w⁻¹ ^ (l+1)) (eq (l+1) (Finset.mem_range.mp hl) j p hp)
    exact (congrArg norm he).trans_le (hb j p hp w hw)
  have hc : F.constantNorm ≤ ENNReal.ofReal C * F.principalNorm ρ :=
    (h L hL hn D m hm s hs).1
  have hc' : F.constantNorm ≤ ENNReal.ofReal (C * M) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact hc.trans (mul_le_mul_of_nonneg_left ((F.circle_iff hM).mpr hcir) (by exact bot_le))
  intro j p hp
  rw [← eq 0 (Nat.zero_le _) j p hp]
  exact (F.constant_iff (mul_nonneg hC.le hM)).mp hc' j p hp

end UnitLift

end KT3.SerreRestriction.StepTwo.ProductCover
end
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.bundleEstimate_iff
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.fixed_bound
