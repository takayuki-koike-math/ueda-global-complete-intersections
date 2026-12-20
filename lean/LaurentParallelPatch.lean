import ParallelLocalGauge

/-! # From unrotated Laurent polynomials and one numerator to a parallel patch -/

namespace KT3
open Filter Topology Set Step2Flat
open scoped ContDiff ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6200

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {α β : E → Form E 1} {p : ℕ}

abbrev PolydiscSpace (n : ℕ) := Fin n → ℂ

def chartValue {n : ℕ} (m : ℕ) (f : ℕ → PolydiscSpace n → ℂ)
    (w : PolydiscSpace n → ℂ) (z : PolydiscSpace n) : ℂ :=
  ∑ l ∈ Finset.range (m+1), f l z * (w z)⁻¹ ^ l

theorem analytic_chartValue {n m : ℕ} {z : PolydiscSpace n}
    {f : ℕ → PolydiscSpace n → ℂ} {w : PolydiscSpace n → ℂ}
    (hf : ∀ l ≤ m, AnalyticAt ℂ (f l) z)
    (hw : AnalyticAt ℂ w z) (hn : w z ≠ 0) :
    AnalyticAt ℂ (chartValue m f w) z :=
  Finset.analyticAt_fun_sum (Finset.range (m+1))
    (f := fun l z => f l z * (w z)⁻¹ ^ l)
    (fun l hl => (hf l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).mul ((hw.inv hn).pow l))

variable [FiniteDimensional ℝ E]

/-- All functions of complex variables are read in a common holomorphic chart z.
Only the unrotated difference is divided. The numerator is given in the
reference frame k and the remaining local equations are multiples of wₖ. -/
structure LaurentParallelPatch (α : E → Form E 1) (p : ℕ) where
  J : Type
  k : J
  s : Finset J
  U : Set E
  V : Set E
  ho : IsOpen U
  conn : IsPreconnected U
  nonempty : U.Nonempty
  hv : IsOpen V
  sub : V ⊆ U
  dense : U ⊆ closure V
  χ : J → E → ℝ
  weight : ∀ j ∈ s, ContDiffOn ℝ ∞ (χ j) U
  partition : ∀ y ∈ V, ∑ j ∈ s, χ j y = 1
  β : E → Form E 1
  gauge : LocalGauge U α β J k
  n : ℕ
  z : E → PolydiscSpace n
  smoothz : ContDiffOn ℝ ∞ z U
  N : E → Form E p
  smoothN : ContDiffOn ℝ ∞ N U
  closedN : ∀ y ∈ V, covariant β N y = 0
  maximal : ∀ y ∈ V, FullDegree (List.ofFn (chartOne (fderiv ℝ z y))) (N y)
  m : ℕ
  f : J → ℕ → PolydiscSpace n → ℂ
  w : J → PolydiscSpace n → ℂ
  coeff : ∀ j ∈ s, ∀ l ≤ m, ∀ y ∈ V, AnalyticAt ℂ (f j l) (z y)
  eqn : ∀ j, ∀ y ∈ U, AnalyticAt ℂ (w j) (z y)
  away : ∀ j, ∀ y ∈ V, w j (z y) ≠ 0
  ratio : J → PolydiscSpace n → ℂ
  ratioHol : ∀ j, ∀ y ∈ U, AnalyticAt ℂ (ratio j) (z y)
  ratioEq : ∀ j, ∀ y ∈ V, w j (z y) = ratio j (z y) * w k (z y)
  R : J → PolydiscSpace n → ℂ
  quotientHol : ∀ j ∈ s, ∀ y ∈ U, AnalyticAt ℂ (R j) (z y)
  glue : ∀ j ∈ s, ∀ y ∈ V, gauge.t j * chartValue m (f k) (w k) (z y)
    - chartValue m (f j) (w j) (z y) = w j (z y) * R j (z y)

namespace LaurentParallelPatch
variable (P : LaurentParallelPatch α p)

def value (j : P.J) (y : E) := chartValue P.m (P.f j) (P.w j) (P.z y)
def q (j : P.J) (y : E) := (P.gauge.b j)⁻¹ * P.value j y
def r (j : P.J) (y : E) := (P.gauge.b j)⁻¹ * P.R j (P.z y)
def Ξ (y : E) : Form E p := (P.w P.k (P.z y))⁻¹ • P.N y

theorem smooth_comp {f : PolydiscSpace P.n → ℂ}
    (h : ∀ y ∈ P.U, AnalyticAt ℂ f (P.z y)) :
    ContDiffOn ℝ ∞ (f ∘ P.z) P.U := by
  intro y hy
  exact ((h y hy).contDiffAt.restrict_scalars ℝ).comp_contDiffWithinAt y (P.smoothz y hy)

theorem smoothΞ : ContDiffOn ℝ ∞ P.Ξ P.V :=
  (((P.smooth_comp (P.eqn P.k)).mono P.sub).inv (P.away P.k)).smul (P.smoothN.mono P.sub)

def numerator (j : P.J) : PoleNumerator P.U P.V (P.w j ∘ P.z) P.Ξ where
  N y := P.ratio j (P.z y) • P.N y
  smooth := (P.smooth_comp (P.ratioHol j)).smul P.smoothN
  simple y hy := by
    change P.w j (P.z y) • ((P.w P.k (P.z y))⁻¹ • P.N y) = _
    rw [P.ratioEq j y hy,← mul_smul,mul_assoc,mul_inv_cancel₀ (P.away P.k y hy),mul_one]

def toParallel : ParallelPatch α p where
  J := P.J
  s := P.s
  k := P.k
  U := P.U
  V := P.V
  ho := P.ho
  conn := P.conn
  hv := P.hv
  sub := P.sub
  dense := P.dense
  χ := P.χ
  weight := P.weight
  partition := P.partition
  β := P.β
  Ξ := P.Ξ
  smoothΞ := P.smoothΞ
  closedΞ := fun y hy => closed_divide
    ((P.smoothz.contDiffAt (P.ho.mem_nhds (P.sub hy))).differentiableAt (by simp))
    (P.eqn P.k y (P.sub hy)) (P.away P.k y hy)
    ((P.smoothN.contDiffAt (P.ho.mem_nhds (P.sub hy))).differentiableAt (by simp))
    (P.closedN y hy) (P.maximal y hy)
  n := P.n
  z := P.z
  smoothz := P.smoothz
  maximal := fun y hy => (P.maximal y hy).smul _
  q := P.q
  hol := by
    intro j hj y hy
    have h := analytic_chartValue (fun l hl => P.coeff j hj l hl y hy)
      (P.eqn j y (P.sub hy)) (P.away j y hy)
    exact ⟨fun z => (P.gauge.b j)⁻¹ * chartValue P.m (P.f j) (P.w j) z,
      analyticAt_const.mul h,EventuallyEq.rfl⟩
  frame := P.gauge.frame
  τ := P.gauge.τ
  atPoint := fun j _ => P.nonempty.imp fun y hy => ⟨hy,P.gauge.transition j y⟩
  w := fun j => P.w j ∘ P.z
  r := P.r
  smoothr := fun j hj => contDiffOn_const.mul (P.smooth_comp (P.quotientHol j hj))
  quotient := fun j hj y hy => P.gauge.quotient j (P.glue j hj y hy)
  pole := P.numerator

/-- In the common gauge the phases used to normalize q and the frame cancel. -/
def term (j : P.J) (y : E) : Form E p :=
  ((P.gauge.t j)⁻¹ * P.value j y * P.gauge.T.ε y) • P.Ξ y

def A (y : E) : Form E p := ∑ j ∈ P.s, P.χ j y • P.term j y

/-- The formula for B makes sense on the whole patch, with no inverse
of a local defining function in its expression. -/
def difference (j : P.J) (y : E) : Form E p :=
  ((P.gauge.t j)⁻¹ * (-P.R j (P.z y)) * P.gauge.T.ε y) •
    (P.ratio j (P.z y) • P.N y)

def B (y : E) : Form E (p+1) :=
  ∑ j ∈ P.s, ANNS.ExteriorSymbol.wedge (fderiv ℝ (P.χ j) y) (P.difference j y)

theorem term_eq (j : P.J) (y : E) : P.toParallel.toRegularized.a j y = P.term j y :=
  congrArg (fun c : ℂ => c • P.Ξ y) (P.gauge.coefficient j y (P.value j y))

theorem difference_eq (j : P.J) (y : E) :
    P.toParallel.toRegularized.difference j y = P.difference j y := by
  change (-( (P.gauge.b j)⁻¹ * P.R j (P.z y)) * (P.gauge.frame j).ε y) •
    (P.ratio j (P.z y) • P.N y) = _
  rw [← mul_neg,P.gauge.coefficient]
  rfl

theorem total_eq : P.toParallel.toRegularized.toPartition.total = P.A := by
  funext y
  exact Finset.sum_congr rfl fun j _ => congrArg (fun u : Form E p => P.χ j y • u) (P.term_eq j y)

theorem B_eq : P.toParallel.toRegularized.B = P.B := by
  funext y
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (ANNS.ExteriorSymbol.wedge (fderiv ℝ (P.χ j) y)) (P.difference_eq j y)

theorem smooth_A : ContDiffOn ℝ ∞ P.A P.V := by
  rw [← P.total_eq]
  exact ContDiffOn.sum fun j hj =>
    ((P.weight j hj).mono P.sub).smul (P.toParallel.toRegularized.smooth_a j hj)

theorem smooth_B : ContDiffOn ℝ ∞ P.B P.U :=
  P.B_eq ▸ P.toParallel.toRegularized.smooth_B

theorem derivative_A (y : E) (hy : y ∈ P.V) : covariant α P.A y = P.B y := by
  rw [← P.total_eq,← P.B_eq]
  exact P.toParallel.toRegularized.derivative_A y hy

theorem closed_B (y : E) (hy : y ∈ P.U) : covariant α P.B y = 0 := by
  rw [← P.B_eq]
  exact P.toParallel.toRegularized.closed_B y hy

end LaurentParallelPatch
end
end KT3
#print axioms KT3.analytic_chartValue
#print axioms KT3.LaurentParallelPatch.numerator
#print axioms KT3.LaurentParallelPatch.toParallel
#print axioms KT3.LaurentParallelPatch.total_eq
#print axioms KT3.LaurentParallelPatch.B_eq
#print axioms KT3.LaurentParallelPatch.smooth_A
#print axioms KT3.LaurentParallelPatch.smooth_B
#print axioms KT3.LaurentParallelPatch.derivative_A
#print axioms KT3.LaurentParallelPatch.closed_B
