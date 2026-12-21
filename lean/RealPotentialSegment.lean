module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Normalized primitives of smooth closed one-forms on convex open sets

Integrate the one-form on straight segments from a fixed base point. For
complex-valued forms the imaginary part, divided by π, gives a real
potential in turns for the difference between the conjugate and the form. -/

@[expose] public section
noncomputable section

namespace ANNS.ConvexPrimitive
open Set Filter Topology
open scoped ContDiff ComplexConjugate

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def read : (E [⋀^Fin 1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem symmetric {α : E → E [⋀^Fin 1]→L[ℝ] F} {x : E}
    (hd : DifferentiableAt ℝ α x) (hc : extDeriv α x = 0) (u v : E) :
    fderiv ℝ (read ∘ α) x u v = fderiv ℝ (read ∘ α) x v u := by
  rw [(read.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  have hh := congrArg (fun t : E [⋀^Fin 2]→L[ℝ] F => t ![u,v]) hc
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul] at hh
  have h₁ : (0 : Fin 2).removeNth ![u,v] = fun _ => v := by funext j; fin_cases j; rfl
  have h₂ : (1 : Fin 2).removeNth ![u,v] = fun _ => u := by funext j; fin_cases j; rfl
  rw [h₁,h₂,← sub_eq_add_neg] at hh
  exact sub_eq_zero.mp hh

variable {U : Set E} {z : E}

theorem normalized [CompleteSpace F] {α : E → E [⋀^Fin 1]→L[ℝ] F}
    (ho : IsOpen U) (hc : Convex ℝ U) (hw : ContDiffOn ℝ ∞ α U)
    (he : ∀ y ∈ U, extDeriv α y = 0) (hz : z ∈ U) :
    ∃ f : E → F, f z = 0 ∧ ContDiffOn ℝ ∞ f U ∧ ∀ y ∈ U, HasFDerivAt f (read (α y)) y := by
  let θ := read ∘ α
  let f := fun x => ∫ᶜ w in Path.segment z x, θ w
  have hs : ContDiffOn ℝ ∞ θ U := read.contDiff.comp_contDiffOn hw
  have hd (x : E) (hx : x ∈ U) : HasFDerivAt f (θ x) x := by
    apply HasFDerivWithinAt.hasFDerivAt _ (ho.mem_nhds hx)
    exact hc.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (fun y hy => ((hs.contDiffAt (ho.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy v _ w _ => symmetric
        ((hw.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)) (he y hy) v w) hz hx
  refine ⟨f,?_,(contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr ⟨fun y hy =>
    (hd y hy).differentiableAt.differentiableWithinAt, hs.congr fun y hy =>
      (hd y hy).fderiv⟩, hd⟩
  simp [f, curveIntegral_segment]

theorem real_turns {α : E → E [⋀^Fin 1]→L[ℝ] ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hw : ContDiffOn ℝ ∞ α U)
    (he : ∀ y ∈ U, extDeriv α y = 0) (hz : z ∈ U) :
    ∃ p : E → ℝ, p z = 0 ∧ ContDiffOn ℝ ∞ p U ∧ ∀ y ∈ U, ∀ v : Fin 1 → E,
      fderiv ℝ (fun x => -(2 * Real.pi * Complex.I) * (p x : ℂ)) y (v 0) =
        conj (α y v) - α y v := by
  obtain ⟨f,hz',hf,hd⟩ := normalized ho hc hw he hz
  refine ⟨fun x => (f x).im / Real.pi,by simp [hz'],
    (Complex.imCLM.contDiff.comp_contDiffOn hf).div_const _,?_⟩
  have h (w : ℂ) : -(2 * Real.pi * Complex.I) * ((w.im / Real.pi : ℝ) : ℂ) = conj w - w := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    field_simp [Real.pi_ne_zero]
    ring
  intro y hy v
  have ht := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y (hd y hy)).sub (hd y hy)
  simp only [h]
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f - f) y (v 0) = _
  rw [ht.fderiv]
  have hv : read (α y) (v 0) = α y v :=
    congrArg (α y) (funext fun j => congrArg v (Subsingleton.elim 0 j))
  change conj (read (α y) (v 0)) - read (α y) (v 0) = _
  rw [hv]

end ANNS.ConvexPrimitive

#print axioms ANNS.ConvexPrimitive.symmetric
#print axioms ANNS.ConvexPrimitive.normalized
#print axioms ANNS.ConvexPrimitive.real_turns
