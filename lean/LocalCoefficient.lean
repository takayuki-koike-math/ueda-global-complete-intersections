import Step2Flat

/-!
# Proposition 4.1, Step 2. Closedness in a local unit frame

The holomorphic degree condition is represented by a list of holomorphic
coordinate covectors. A top-degree expression contains each of them once.
The derivative of a holomorphic multiplier lies in their complex span.
-/
namespace KT3.Step2Flat
open ANNS ANNS.ScalarExteriorProduct
open ContinuousAlternatingMap (ofSubsingletonLIE alternatizeUncurryFin_add
  alternatizeUncurryFin_smul)
open Filter Topology
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ} {x : E}

/-- The differential of a complex function as a complex-valued real one-form. -/
def dc (q : E → ℂ) (y : E) : Form E 1 :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1) (fderiv ℝ q y)

omit [FiniteDimensional ℝ E] in
theorem dc_linear (q : E → ℂ) (y : E) : oneToLinear (dc q y) = fderiv ℝ q y :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).symm_apply_apply _

theorem left_add_one (a b : Form E 1) (u : Form E p) :
    left (a+b) u = left a u + left b u := by
  simp only [left_eq, ← wedgeCLM_apply, map_add, smul_add]

theorem left_smul_one (c : ℂ) (a : Form E 1) (u : Form E p) :
    left (c • a) u = c • left a u := by
  simp only [left_eq, ← wedgeCLM_apply, map_smul]
  exact smul_comm _ _ _

theorem left_smul_form (c : ℂ) (a : Form E 1) (u : Form E p) :
    left a (c • u) = c • left a u := by
  simp only [left_eq, ← wedgeCLM_apply, map_smul, smul_apply]
  exact smul_comm _ _ _

theorem left_anticomm (a b : Form E 1) (u : Form E p) :
    left a (left b u) = -left b (left a u) := by
  have h := left_square (a+b) u
  rw [left_add_one a b u, left_add_one, map_add, map_add, left_square a u, left_square b u,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Wedge all the holomorphic coordinate factors with the remaining part. -/
def topWedge : (z : List (Form E 1)) → Form E p → Form E (p + z.length)
  | [], u => u
  | a :: z, u => left a (topWedge z u)

def TopDegree (z : List (Form E 1)) (u : Form E p) : Prop := ∀ a ∈ z, left a u = 0

theorem topWedge_degree (z : List (Form E 1)) (u : Form E p) :
    TopDegree z (topWedge z u) := by
  induction z with
  | nil => simp [TopDegree]
  | cons a z ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact left_square _ _
    · change left b (left a (topWedge z u)) = 0
      rw [left_anticomm, ih b hb, map_zero, neg_zero]

omit [FiniteDimensional ℝ E] in
private theorem smul_nil_form (c : ℂ) : c • (0 : Form E p) = 0 := by
  ext v
  change c • (0 : ℂ) = 0
  exact smul_zero c

theorem TopDegree.annihilates {z : List (Form E 1)} {u : Form E p} (hu : TopDegree z u)
    {θ : Form E 1} (ht : θ ∈ Submodule.span ℂ {a | a ∈ z}) : left θ u = 0 := by
  induction ht using Submodule.span_induction with
  | mem a ha => exact hu a ha
  | zero => simp only [left_eq, ← wedgeCLM_apply, map_zero, smul_zero]
  | add a b _ _ ha hb => rw [left_add_one, ha, hb, add_zero]
  | smul c a _ ha => rw [left_smul_one, ha, smul_nil_form]

theorem extDeriv_complex_smul {f : E → ℂ} {u : E → Form E p}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    extDeriv (fun y => f y • u y) x = left (dc f x) (u x) + f x • extDeriv u x := by
  have he := alternation_smul_one (u x) (dc f x)
  rw [dc_linear] at he
  rw [extDeriv, fderiv_fun_smul hf hu, alternatizeUncurryFin_add,
    alternatizeUncurryFin_smul, he, left_eq, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact add_comm _ _

theorem covariant_complex_smul (α : E → Form E 1) {f : E → ℂ} {u : E → Form E p}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    covariant α (fun y => f y • u y) x = left (dc f x) (u x) + f x • covariant α u x := by
  rw [covariant_apply, extDeriv_complex_smul hf hu, left_smul_form,
    add_assoc, ← smul_add, covariant_apply]

/-- In the tensor frame the transition factor ε changes the connection
one-form from β on the F factor to α on the tensor product. -/
theorem frame_closed {α β : E → Form E 1} {ε : E → ℂ} {Ξ : E → Form E p}
    (hε : DifferentiableAt ℝ ε x) (hΞ : DifferentiableAt ℝ Ξ x)
    (hframe : dc ε x + ε x • α x = ε x • β x)
    (hclosed : covariant β Ξ x = 0) :
    covariant α (fun y => ε y • Ξ y) x = 0 := by
  rw [covariant_complex_smul α hε hΞ, covariant_apply, smul_add, add_left_comm,
    ← left_smul_one, ← left_add_one, hframe, left_smul_one, ← smul_add,
    ← covariant_apply, hclosed, smul_zero]

/-- This is ∇(q ε ⊗ Ξ)=0 on the punctured patch. -/
theorem local_closed {α β : E → Form E 1} {q ε : E → ℂ} {Ξ : E → Form E p}
    {z : List (Form E 1)}
    (hq : DifferentiableAt ℝ q x) (hε : DifferentiableAt ℝ ε x)
    (hΞ : DifferentiableAt ℝ Ξ x)
    (hframe : dc ε x + ε x • α x = ε x • β x)
    (hclosed : covariant β Ξ x = 0)
    (hhol : dc q x ∈ Submodule.span ℂ {a | a ∈ z}) (htop : TopDegree z (Ξ x)) :
    covariant α (fun y => (q y * ε y) • Ξ y) x = 0 := by
  simp only [mul_smul]
  rw [covariant_complex_smul α (u := fun y => ε y • Ξ y) hq (hε.smul hΞ),
    frame_closed hε hΞ hframe hclosed,
    left_smul_form, htop.annihilates hhol, smul_nil_form, smul_nil_form, add_zero]

omit [FiniteDimensional ℝ E] in
/-- Smooth dependence of the real exterior symbol on a partition weight
and an already regularized form. -/
theorem smooth_symbol {U : Set E} (ho : IsOpen U) {χ : E → ℝ} {u : E → Form E p}
    (hχ : ContDiffOn ℝ ∞ χ U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun y => ExteriorSymbol.wedge (fderiv ℝ χ y) (u y)) U := by
  have h := (ExteriorDerivative.contDiffOn_extDeriv E ℂ p ho (hχ.smul hu)).sub
    (hχ.smul (ExteriorDerivative.contDiffOn_extDeriv E ℂ p ho hu))
  apply h.congr
  intro y hy
  exact (ExteriorSymbol.extDeriv_commutator
    ((hχ.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
    ((hu.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))).symm

end
end KT3.Step2Flat

#print axioms KT3.Step2Flat.topWedge_degree
#print axioms KT3.Step2Flat.TopDegree.annihilates
#print axioms KT3.Step2Flat.extDeriv_complex_smul
#print axioms KT3.Step2Flat.covariant_complex_smul
#print axioms KT3.Step2Flat.frame_closed
#print axioms KT3.Step2Flat.local_closed
#print axioms KT3.Step2Flat.smooth_symbol
