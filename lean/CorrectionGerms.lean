import CorrectionStages
import Linearize

/-! # Convergent inverse germs on the actual overlaps -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable (f : Site U → ℕ → ℂ)

/-- Both inverse functions solve the full equation. The second equality is
the reciprocal-frame convention on the complement of the divisor. -/
def GluedInverse (hn : P.Normalized N) : Prop :=
  ∀ D ∈ P.tests hn, ∃ u v : H (n+1) → ℂ,
    Solution D.p D.left f D.w u ∧ Solution D.p D.right f D.wk v ∧
      (∀ᶠ x in 𝓝 D.p, D.t * v x = u x) ∧
      (∀ᶠ x in 𝓝 D.p, D.wk x ≠ 0 → (v x)⁻¹ = D.t * (u x)⁻¹)

theorem glued (hn : P.Normalized N) {C ρ : ℝ}
    (hC : 0 < C) (hρ : 0 < ρ) (h : PowerBound (P.tests hn) C ρ)
    (hf : P.FiniteSystem f N) : P.GluedInverse f hn := by
  rintro _ ⟨j,k,p,hj,hk,rfl⟩
  have hs := P.stages_of_system f hn hf
  have ha := fun m : ℕ => hf.hol (m+1) (Nat.succ_pos m)
  exact h.linearize_pair hC hρ hs (P.tested hn hj hk)
    (P.regular_family f hj hj ha) (P.regular_family f hj hk ha)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.glued
