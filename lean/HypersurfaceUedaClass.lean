import UedaCocycleClass
import UedaConormalFrame
import UedaLaurentAxis
import JetDivisionIdeal

/-! # §2.4. The usual hypersurface class and the inverse-power obstruction -/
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

namespace KT3.CI.Ueda
noncomputable section
open KT3.SerreRestriction.StepTwo KT3.FlatPicard
open ANNS.ChapterIII.FiberExpansion

open AnalyticGeometry.Adjunction KT3.LaurentFamily
open ProductCover (IdealOrder)
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n m : ℕ} {N : Edges U Torus} {u : J → X → ℂ}

/-- Input in terms of the ideal-power condition of §2.4. -/
theorem of_type {P : ProductCover i U n}
    (hd : ∀ j y, y ∈ U j → AX.Good (u j) (i.val.base y) ∧ u j (i.val.base y) = 0 ∧
      fderiv ℂ (u j ∘ (P.c j).symm) (P.z j y) =
        fderiv ℂ (P.w j ∘ (P.c j).symm) (P.z j y))
    (hg : ∀ j k y, y ∈ U j → y ∈ U k →
      IdealOrder i (i.val.base y) (m+2) (fun x => transition N j k y * u k x - u j x)) :
    P.JetSystem N m u := by
  refine ⟨fun j y hy => (hd j y hy).1,?_,?_⟩
  · intro j y hy
    apply P.fixed_linear_term hy (hd j y hy).1
    · exact ((U j).isOpen.eventually_mem hy).mono fun z hz => (hd j z hz).2.1
    · exact ((U j).isOpen.eventually_mem hy).mono fun z hz => (hd j z hz).2.2
  · intro j k y hj hk
    exact (P.order_iff_ideal ((P.trace j y).mpr hj)).mpr (hg j k y hj hk)

variable [CompactSpace X] [T2Space X] {q : ℕ}
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    {P : ProductCover i U (q+1)} (cov : iSup U = ⊤)
    (cl : Cech.Closed N) (hn : P.Normalized N) (h : P.JetSystem N m u)

local notation "L" => Line.dual (Line.power (normalLine hi bx by') (m+1))
local notation "B" => conormalFrame hi bx by' P (m+1)
local notation "H" => conormal_presents hi bx by' P cov hn (m+1)

include h in
/-- The conormal functional computed with the new equation is unchanged. -/
theorem system_project (j : J) (y : Y) (hj : y ∈ U j)
    (t : X) (ht : i.val.base y ∈ (bx.coord t).source)
    (v : (TA bx).V (i.val.base y)) :
    IntrinsicNormal.project i bx by' y v =
      grad bx t (u j) (i.val.base y) ((TA bx).data.read t (i.val.base y) v) •
        CLPT.BundleFrame.atPoint (normalLine hi bx by') (normalFrame hi bx by' P j) hj := by
  obtain ⟨a,ha,ha1,he⟩ := P.jet_unit h hj
  have he' : u j =ᶠ[𝓝 (show X from i.val.base y)] a * P.w j := by
    filter_upwards [he] with x hx
    exact hx.trans (mul_comm _ _)
  rw [grad_product bx (P.jet_w hj) ha (P.jet_zero hj) he' ht,ha1,one_smul]
  exact dw_project hi bx by' P j y hj t ht v

/-- The usual μth class, μ=m+1, in H¹(Y,N^{-μ}). -/
def uedaClass : CechOne.HOne (L).sheaf :=
  obstruction h cl hn B cov H

theorem ueda_value (j k : J) (p : ↥(U j ⊓ U k)) :
    UedaEstimate.Bundle.oneValues A B (Twist.writeOne A B (hol_coeff h)) (j,k) p.val =
      coeff h j k p.val := by
    exact Twist.writeOne_eval A (conormalFrame hi bx by' P (m+1)) (hol_coeff h) p

theorem uedaClass_zero :
    uedaClass hi bx by' cov cl hn h = 0 ↔ ∃ F, Corrects h F :=
  zero_iff h cl hn B cov H

theorem uedaClass_gluing :
    uedaClass hi bx by' cov cl hn h = 0 ↔
      ∃ F : J → Y → ℂ, Hol A U F ∧ ThroughConstant P N m u F := by
  rw [uedaClass_zero]
  exact exists_congr fun F =>
    and_congr_right fun hf => (through_constant_iff h F hf).symm

end
end KT3.CI.Ueda
#print axioms KT3.CI.Ueda.of_type
#print axioms KT3.CI.Ueda.system_project
#print axioms KT3.CI.Ueda.uedaClass
#print axioms KT3.CI.Ueda.ueda_value
#print axioms KT3.CI.Ueda.uedaClass_zero
#print axioms KT3.CI.Ueda.uedaClass_gluing
