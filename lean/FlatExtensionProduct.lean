import FlatExtension
import ProductCover
import LaurentDivideChart

/-! # The specified products provide the contractible patches for extension -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)

/-- Product chart with a common scalar normal radius, in complex coordinates. -/
def HasProducts (ρ : ℝ) : Prop :=
  ∀ j, scalarBlocks n '' (P.c j '' (P.W j : Set X)) =
    (P.d j '' (O j : Set Y)) ×ˢ Metric.ball (0 : ℂ) ρ

theorem convex_ambient {ρ : ℝ} (h : P.HasProducts ρ)
    (j : J) (hc : Convex ℝ (P.d j '' (O j : Set Y))) :
    Convex ℝ (P.c j '' (P.W j : Set X)) := by
  let L := (scalarBlocks n).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ
  have ht := (hc.prod (convex_ball (0 : ℂ) ρ)).linear_image L
  rw [← h j] at ht
  have he : L ∘ scalarBlocks n = id := funext (scalarBlocks n).symm_apply_apply
  have he' : L '' (scalarBlocks n '' (P.c j '' (P.W j : Set X))) = (P.c j '' (P.W j : Set X)) := by
    rw [← Set.image_comp,he,Set.image_id]
  rwa [he'] at ht

theorem chart_contractible (j : J) (hne : (O j : Set Y).Nonempty)
    (hc : Convex ℝ (P.c j '' (P.W j : Set X))) : ContractibleSpace ↥(P.W j) := by
  obtain ⟨p,hp⟩ := hne
  exact FlatExtension.chart_contractible (X := X) _ _ (P.src j)
    ⟨i.val.base p,(P.trace j p).mpr hp⟩ hc

theorem product_contractible {ρ : ℝ} (h : P.HasProducts ρ)
    (hc : ∀ j, Convex ℝ (P.d j '' (O j : Set Y))) (hne : ∀ j, (O j : Set Y).Nonempty)
    (j : J) : ContractibleSpace ↥(P.W j) :=
  P.chart_contractible j (hne j) (P.convex_ambient h j (hc j))

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.convex_ambient
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.chart_contractible
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.product_contractible
