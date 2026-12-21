import JetOrder
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # Truncated changes of coordinates preserve the order of contact -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1200000

namespace KT3.Jet
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {w f g u v : X → ℂ} {d m : ℕ}

def poly (b : ℕ → ℂ) (m : ℕ) (z : ℂ) :=
  z + ∑ l ∈ Finset.Icc 1 m, b l * z^(l+1)

theorem next_poly (b : ℕ → ℂ) (m : ℕ) (z : ℂ) :
    poly b (m+1) z = poly b m z + b (m+1) * z^(m+2) := by
  rw [poly,poly,Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1),← add_assoc z]

theorem same_poly {b c : ℕ → ℂ} (he : ∀ l, 0 < l → l ≤ m → b l = c l) (z : ℂ) :
    poly b m z = poly c m z := by
  unfold poly
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [he l (Finset.mem_Icc.mp hl).1
    (Finset.mem_Icc.mp hl).2]

def slope (b : ℕ → ℂ) (m : ℕ) (z y : ℂ) :=
  1 + ∑ l ∈ Finset.Icc 1 m, b l *
    ∑ i ∈ Finset.range (l+1), z^i * y^(l+1-1-i)

theorem slope_mul (b : ℕ → ℂ) (m : ℕ) (z y : ℂ) :
    slope b m z y * (z-y) = poly b m z - poly b m y := by
  rw [slope,add_mul,one_mul,Finset.sum_mul,poly,poly,add_sub_add_comm,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_assoc,geom_sum₂_mul,mul_sub]

theorem slope_zero (b : ℕ → ℂ) (m : ℕ) : slope b m 0 0 = 1 := by
  rw [slope,add_eq_left]
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 from
    (show 0 < l from (Finset.mem_Icc.mp hl).1).ne')
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => ?_
  cases i <;> simp

theorem sum_good {s : Finset ℕ} {a : ℕ → X → ℂ} (h : ∀ l ∈ s, A.Good (a l) x) :
    A.Good (fun y => ∑ l ∈ s, a l y) x :=
  Finset.analyticAt_fun_sum s (f := fun l => a l ∘ (A.chart x).e.symm) h

variable {b : X → ℕ → ℂ}

theorem poly_good (hb : ∀ l, 0 < l → A.Good (fun z => b z l) x) (hu : A.Good u x) (m : ℕ) :
    A.Good (fun y => poly (b y) m (u y)) x :=
  hu.add (sum_good (s := Finset.Icc 1 m) (a := fun l y => b y l * u y ^ (l+1))
    fun l hl => mul (hb l (Finset.mem_Icc.mp hl).1) (pow hu _))

theorem poly_order (hb : ∀ l, 0 < l → A.Good (fun z => b z l) x)
    (hu : A.Good u x) (hv : A.Good v x) (hz : u x = 0) (hz' : v x = 0) :
    Order A x w d (fun y => w y - poly (b y) m (u y) - (w y - poly (b y) m (v y))) ↔
      Order A x w d (fun y => v y - u y) := by
  let L y := slope (b y) m (v y) (u y)
  have ha : A.Good L x := by
    refine (constant 1).add (sum_good (s := Finset.Icc 1 m)
      (a := fun l y => b y l * ∑ i ∈ Finset.range (l+1), v y^i * u y^(l+1-1-i)) ?_)
    intro l hl
    refine mul (hb l (Finset.mem_Icc.mp hl).1) (sum_good (s := Finset.range (l+1))
      (a := fun i y => v y^i * u y^(l+1-1-i)) ?_)
    exact fun _ _ => mul (pow hv _) (pow hu _)
  have hn : L x ≠ 0 := by simp [L,hz,hz',slope_zero]
  have he : (fun y => w y - poly (b y) m (u y) - (w y - poly (b y) m (v y))) =
      fun y => L y * (v y - u y) := by
    funext y
    unfold L
    rw [slope_mul]
    ring
  rw [he]
  exact ⟨fun h => h.cancel ha hn,fun h => h.times ha⟩

end
end KT3.Jet
#print axioms KT3.Jet.next_poly
#print axioms KT3.Jet.same_poly
#print axioms KT3.Jet.slope_mul
#print axioms KT3.Jet.poly_good
#print axioms KT3.Jet.poly_order
