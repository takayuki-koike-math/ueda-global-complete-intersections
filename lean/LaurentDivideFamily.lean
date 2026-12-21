import LaurentDivide
import RotatedParallel

/-! # The holomorphic difference quotient on a common ambient chart

The overlap estimate is imposed on the two Laurent expressions in the same
chart. Each expression uses its own moving base and defining equation.
-/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
namespace KT3.LaurentFamily
open Leading Laurent Set ComplexGeometry
noncomputable section

variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y} {d : ℕ}
    {A : ComplexGeometry.Atlas Y} (F : LaurentFamily A O Q)
    (q : Q) (j k : J) (p : Y) (base : J → PolydiscSpace d → Y)
    (w : J → PolydiscSpace d → ℂ) {x : PolydiscSpace d}

def difference (z : PolydiscSpace d) : ℂ :=
  transition (F.edge q) j k p *
    value (F.cap q) (F.coeff q) k (base k z) (w k z) -
    value (F.cap q) (F.coeff q) j (base j z) (w j z)

theorem analyticValue_near (hj : HolBase A (base j) x) (mj : base j x ∈ O j)
    (aj : AnalyticAt ℂ (w j) x) :
    ∀ᶠ z in 𝓝 x, w j z ≠ 0 → AnalyticAt ℂ (fun y =>
      value (F.cap q) (F.coeff q) j (base j y) (w j y)) z := by
  have hc : ∀ᶠ z in 𝓝 x, ∀ l : Fin (F.cap q+1),
      AnalyticAt ℂ (F.coeff q l j ∘ base j) z :=
    eventually_all.mpr fun l =>
      (hj.pull (F.hol q l (Nat.le_of_lt_succ l.isLt) j _ mj)).eventually_analyticAt
  filter_upwards [aj.eventually_analyticAt,hc] with z hz hcz hne
  exact analytic_chartValue (m := F.cap q) (f := fun l => F.coeff q l j ∘ base j)
    (fun l hl => hcz ⟨l,Nat.lt_succ_of_le hl⟩) hz hne

/-- The overlap bound is needed only along the divisor. The extension uses
the same function on every germ and can be used for all pole caps. -/
theorem quotientHol (hj : HolBase A (base j) x) (hk : HolBase A (base k) x)
    (mj : base j x ∈ O j) (mk : base k x ∈ O k)
    (aj : AnalyticAt ℂ (w j) x) (ak : AnalyticAt ℂ (w k) x)
    (ne : ∀ᶠ z in 𝓝 x, w j z ≠ 0 → w k z ≠ 0)
    (hb : w j x = 0 → F.difference q j k p base w =O[𝓝[{z | w j z ≠ 0}] x] w j) :
    AnalyticAt ℂ (LaurentDivide.quotient (F.difference q j k p base w) (w j)) x := by
  apply LaurentDivide.analyticAt aj _ hb
  filter_upwards [F.analyticValue_near q j base w hj mj aj,
    F.analyticValue_near q k base w hk mk ak,ne] with z hj' hk' hn hz
  exact (analyticAt_const.mul (hk' (hn hz))).sub (hj' hz)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.analyticValue_near
#print axioms KT3.LaurentFamily.quotientHol
