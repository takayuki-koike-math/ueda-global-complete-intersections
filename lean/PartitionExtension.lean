import TubeCoordinates
import LocalCoefficient

/-!
# Proposition 4.1, Step 2. Removing the simple pole

Work in common coordinates around a point of the tube, keeping only the
finitely many partition terms meeting the patch. A reference index k need
not belong to that finite set. On the punctured open V, use the quotient
rⱼₖ = (τⱼₖ qₖ − qⱼ)/wⱼ. Its sign is reversed in the difference Aⱼ − Aₖ.
-/
namespace KT3
open ANNS Step2Flat Filter Topology Set
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ} {α : E → Form E 1}

omit [FiniteDimensional ℝ E] in
/-- Cancellation is done before taking a derivative. Only the product w Ξ
needs to extend smoothly, even when q has a pole of high order. -/
theorem cancel_simple_pole {qj qk εj εk τ w r : ℂ} {Ξ N : Form E p}
    (he : εk = τ * εj) (hr : τ * qk - qj = w * r) (hN : w • Ξ = N) :
    (qj * εj) • Ξ - (qk * εk) • Ξ = (-r * εj) • N := by
  ext v
  simp only [he, ← hN, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  calc
    _ = -(τ * qk - qj) * εj * Ξ v := by ring
    _ = _ := by rw [hr]; ring

/-- Smooth data in the two frames. Nⱼ is the regular numerator dwⱼ ∧ αⱼ.
The functions w, q, τ and r may be expressed in different adapted
coordinates, composed with the changes to this common patch. -/
structure RegularizedPatch (α : E → Form E 1) (p : ℕ) where
  J : Type
  s : Finset J
  k : J
  U : Set E
  V : Set E
  ho : IsOpen U
  hv : IsOpen V
  sub : V ⊆ U
  dense : U ⊆ closure V
  smooth : ContDiffOn ℝ ∞ α U
  flat : ∀ y ∈ V, extDeriv α y = 0
  χ : J → E → ℝ
  weight : ∀ j ∈ s, ContDiffOn ℝ ∞ (χ j) U
  partition : ∀ y ∈ V, ∑ j ∈ s, χ j y = 1
  β : E → Form E 1
  Ξ : E → Form E p
  z : E → List (Form E 1)
  smoothΞ : ContDiffOn ℝ ∞ Ξ V
  closedΞ : ∀ y ∈ V, covariant β Ξ y = 0
  top : ∀ y ∈ V, TopDegree (z y) (Ξ y)
  q : J → E → ℂ
  ε : J → E → ℂ
  τ : J → E → ℂ
  w : J → E → ℂ
  r : J → E → ℂ
  N : J → E → Form E p
  smoothq : ∀ j ∈ s, ContDiffOn ℝ ∞ (q j) V
  hol : ∀ j ∈ s, ∀ y ∈ V, dc (q j) y ∈ Submodule.span ℂ {a | a ∈ z y}
  smoothε : ∀ j ∈ s, ContDiffOn ℝ ∞ (ε j) U
  frame : ∀ j ∈ s, ∀ y ∈ V, dc (ε j) y + ε j y • α y = ε j y • β y
  transition : ∀ j ∈ s, ∀ y ∈ V, ε k y = τ j y * ε j y
  smoothr : ∀ j ∈ s, ContDiffOn ℝ ∞ (r j) U
  quotient : ∀ j ∈ s, ∀ y ∈ V, τ j y * q k y - q j y = w j y * r j y
  smoothN : ∀ j ∈ s, ContDiffOn ℝ ∞ (N j) U
  simple : ∀ j ∈ s, ∀ y ∈ V, w j y • Ξ y = N j y

namespace RegularizedPatch
variable (P : RegularizedPatch α p)

def a (j : P.J) (y : E) : Form E p := (P.q j y * P.ε j y) • P.Ξ y

def difference (j : P.J) (y : E) : Form E p := (-P.r j y * P.ε j y) • P.N j y

def B (y : E) : Form E (p+1) :=
  ∑ j ∈ P.s, ExteriorSymbol.wedge (fderiv ℝ (P.χ j) y) (P.difference j y)

theorem smooth_a (j : P.J) (hj : j ∈ P.s) : ContDiffOn ℝ ∞ (P.a j) P.V :=
  ((P.smoothq j hj).mul ((P.smoothε j hj).mono P.sub)).smul P.smoothΞ

theorem closed_a (y : E) (hy : y ∈ P.V) (j : P.J) (hj : j ∈ P.s) :
    covariant α (P.a j) y = 0 := by
  have h := P.hv.mem_nhds hy
  exact local_closed (((P.smoothq j hj).contDiffAt h).differentiableAt (by simp))
    ((((P.smoothε j hj).mono P.sub).contDiffAt h).differentiableAt (by simp))
    ((P.smoothΞ.contDiffAt h).differentiableAt (by simp))
    (P.frame j hj y hy) (P.closedΞ y hy) (P.hol j hj y hy) (P.top y hy)

theorem difference_eq (j : P.J) (hj : j ∈ P.s) (y : E) (hy : y ∈ P.V) :
    P.difference j y = P.a j y - P.a P.k y :=
  (cancel_simple_pole (P.transition j hj y hy) (P.quotient j hj y hy)
    (P.simple j hj y hy)).symm

theorem smooth_difference (j : P.J) (hj : j ∈ P.s) :
    ContDiffOn ℝ ∞ (P.difference j) P.U :=
  ((P.smoothr j hj).neg.mul (P.smoothε j hj)).smul (P.smoothN j hj)

theorem smooth_B : ContDiffOn ℝ ∞ P.B P.U :=
  ContDiffOn.sum fun j hj => smooth_symbol P.ho (P.weight j hj) (P.smooth_difference j hj)

theorem formula (y : E) (hy : y ∈ P.V) :
    P.B y = ∑ j ∈ P.s, ExteriorSymbol.wedge (fderiv ℝ (P.χ j) y)
      (P.a j y - P.a P.k y) := by
  exact Finset.sum_congr rfl fun j hj => by rw [P.difference_eq j hj y hy]

/-- Supply the patch to the ANNS comparison. The test form need only agree
with the regularized expression on U. -/
def toPartitionOf {B' : E → Form E (p+1)} (he : EqOn B' P.B P.U) : PartitionPatch α B' where
  J := P.J
  s := P.s
  χ := P.χ
  a := P.a
  U := P.U
  V := P.V
  ho := P.ho
  hv := P.hv
  sub := P.sub
  dense := P.dense
  smooth := P.smooth
  flat := P.flat
  partition := P.partition
  weight := fun j hj => (P.weight j hj).mono P.sub
  summand := P.smooth_a
  closed := P.closed_a
  extended := P.smooth_B.congr he
  formula := fun y hy => ⟨P.a P.k y, (he (P.sub hy)).trans (P.formula y hy)⟩

def toPartition : PartitionPatch α P.B := P.toPartitionOf (fun _ _ => rfl)

theorem closed_B : ∀ y ∈ P.U, covariant α P.B y = 0 := P.toPartition.closed_B

theorem derivative_A (y : E) (hy : y ∈ P.V) :
    covariant α (fun x => ∑ j ∈ P.s, P.χ j x • P.a j x) y = P.B y :=
  P.toPartition.derivative_A hy (Eventually.of_forall fun _ => rfl)

end RegularizedPatch
end
end KT3

#print axioms KT3.cancel_simple_pole
#print axioms KT3.RegularizedPatch.closed_a
#print axioms KT3.RegularizedPatch.smooth_B
#print axioms KT3.RegularizedPatch.formula
#print axioms KT3.RegularizedPatch.toPartitionOf
#print axioms KT3.RegularizedPatch.closed_B
#print axioms KT3.RegularizedPatch.derivative_A
