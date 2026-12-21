import FixedLaurentPolynomial
import ProductDisc

/-! # Holomorphic numerators from coefficients on the fixed base charts

All coefficients are pulled back by the chart projection. Analyticity of
a finite inverse on a disk of a common size is not required. -/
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

variable {m : ℕ} (a : ℕ → J → Y → ℂ)

def fixedNumerator (m : ℕ) (a : ℕ → J → Y → ℂ) (j : J) (x : X) :=
  LaurentDivide.cleared (fun l => a l j (P.projectBase j x)) m (P.w j x)

theorem fixed_hol (ha : ∀ l ≤ m, Hol A O (a l)) (j : J) (x : X) (hx : x ∈ P.W j) :
    AX.Good (P.fixedNumerator m a j) x := by
  have hc (l : ℕ) (hl : l ≤ m) : AX.Good (a l j ∘ P.projectBase j) x :=
    (ha l hl j _ (P.project hx).1).comp (P.regular hx)
  have hw : AX.Good (P.w j) x := Atlas.extend_good (eqn (P.frame j)) hx
  clear ha
  induction m with
  | zero => exact hc 0 le_rfl
  | succ m ih =>
    have hb := ih (fun l hl => hc l (Nat.le_succ_of_le hl))
    exact AnalyticAt.add (hc (m+1) le_rfl) (AnalyticAt.mul hw hb)

theorem fixed_pole (j : J) (x : X) (hx : P.w j x ≠ 0) :
    P.fixedNumerator m a j x =
      P.w j x ^ m * value m a j (P.projectBase j x) (P.w j x) :=
  LaurentDivide.clear_value (fun l => a l j (P.projectBase j x)) m hx

theorem fixed_read (ha : ∀ l ≤ m, Hol A O (a l)) {l : ℕ} (hl : l ≤ m)
    {j : J} {p : Y} (hp : p ∈ O j) :
    chartCoeff m (P.c j) (P.d j) (P.fixedNumerator m a j) l p = a l j p := by
  have hx := (P.trace j p).mpr hp
  have hf := chartNumerator_hol (P.c j) _ (P.ambient j) (P.inside hp)
    (P.fixed_hol a ha j _ hx)
  rw [P.scalar_axis hp] at hf
  refine LaurentDivide.recover_cleared (a := fun i => a i j p) hf ?_ hl
  filter_upwards [(P.ray_read hp).filter_mono nhdsWithin_le_nhds] with w hw
  change P.fixedNumerator m a j (P.ray j p w) = _
  rw [fixedNumerator,hw.1,hw.2]

end KT3.SerreRestriction.StepTwo.ProductCover
end
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.fixed_hol
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.fixed_pole
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.fixed_read
