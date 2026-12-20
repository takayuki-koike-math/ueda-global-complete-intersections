module

public import HermitianNormal

/-! # Real isometries from the complex plane to a Hermitian normal plane -/

@[expose] public section
noncomputable section
open scoped ContDiff Manifold Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 7500

namespace ANNS.NormalTube.LocalPlane
open NormalGeometry

variable {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ChartedSpace F P] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : P → M} {y : P}

theorem axes_of_norm (L : ℂ →L[ℝ] E)
    (hm : ∀ z, L z ∈ perpendicular g F i y)
    (hn : ∀ z, Real.sqrt (g.inner (i y) (L z) (L z)) = ‖z‖) :
    IsPair g F i y (L 1) (L Complex.I) := by
  have hs (z : ℂ) : g.inner (i y) (L z) (L z) = ‖z‖ ^ 2 := by
    rw [← hn,Real.sq_sqrt]
    by_cases h : L z = 0
    · simp [h]
    exact (g.pos _ _ h).le
  have h₁ : g.inner (i y) (L 1) (L 1) = 1 := by rw [hs,norm_one,one_pow]
  have h₂ : g.inner (i y) (L Complex.I) (L Complex.I) = 1 := by
    rw [hs,Complex.norm_I,one_pow]
  refine ⟨hm _,hm _,h₁,h₂,?_⟩
  have hh := hs (1 + Complex.I)
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  simp only [map_add,add_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,h₁,h₂,g.symm (i y) (L Complex.I) (L 1)] at hh
  linarith

end ANNS.NormalTube.LocalPlane

namespace ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding
open ComplexTangent NormalTube

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m : ℕ}
    {f : Y → X} (by' : A.Pure m) {bx : AX.Pure (m+1)} (gx : Fundamental.Metric bx)

theorem normal_linear_sign (h : A.Embedding AX f) (y : Y) (L : ℂ →L[ℝ] H (m+1)) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    (∀ z, L z ∈ perpendicular gx.nativeMetric (H m) f y) →
    (∀ z, Real.sqrt (gx.nativeMetric.inner (f y) (L z) (L z)) = ‖z‖) →
    L Complex.I = Complex.I • L 1 ∨ L Complex.I = -(Complex.I • L 1) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro hm hn
  exact h.normal_pair_sign_cast by' gx y (L 1) (L Complex.I) (LocalPlane.axes_of_norm L hm hn)

/-- The same choice between a complex-linear and a conjugate-linear parametrization
works simultaneously for all vectors in this fibre. -/
theorem normal_linear_classify (h : A.Embedding AX f) (y : Y) (L : ℂ →L[ℝ] H (m+1)) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    (∀ z, L z ∈ perpendicular gx.nativeMetric (H m) f y) →
    (∀ z, Real.sqrt (gx.nativeMetric.inner (f y) (L z) (L z)) = ‖z‖) →
    (∀ z : ℂ, L z = z • L 1) ∨ (∀ z : ℂ, L z = conj z • L 1) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro hm hn
  have expand (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
    rw [← map_smul,← map_smul,← map_add]
    simp [Complex.real_smul]
  rcases h.normal_linear_sign by' gx y L hm hn with hp|hp
  · left
    intro z
    rw [expand,hp,← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← add_smul,Complex.re_add_im]
  · right
    intro z
    rw [expand,hp,← Complex.coe_smul,← Complex.coe_smul,smul_neg,← mul_smul,← neg_smul,
      ← add_smul]
    have he := congrArg (starRingEnd ℂ) (Complex.re_add_im z)
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg] at he
    rw [he]

end ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding

#print axioms ANNS.NormalTube.LocalPlane.axes_of_norm
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.normal_linear_sign
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.normal_linear_classify