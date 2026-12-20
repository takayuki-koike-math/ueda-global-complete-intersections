import TubeFrame

/-! # Simultaneous local primitives for all parameters
The common neighborhood is chosen using only a finite basis. The primitive
of a real linear combination is the same combination of the primitives.
-/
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
    {G : Type} [AddCommGroup G] [Module ℝ G]
    {U : Set E} {x : E} {α : G →ₗ[ℝ] E → Form E 1}

structure ParallelPotentials (x : E) (α : G →ₗ[ℝ] E → Form E 1) where
  U : Set E
  ho : IsOpen U
  hx : x ∈ U
  u : G →ₗ[ℝ] E → ℂ
  zero : ∀ g, u g x = 0
  smooth : ∀ g, ContDiffOn ℝ ∞ (u g) U
  derivative : ∀ g y, y ∈ U → α g y = dc (skew (u g)) y

namespace ParallelPotentials

private theorem add {f g : E → ℂ} (hf : DifferentiableAt ℝ (skew f) x)
    (hg : DifferentiableAt ℝ (skew g) x) :
    dc (skew (f + g)) x = dc (skew f) x + dc (skew g) x := by
  have h : skew (f + g) = skew f + skew g := by
    funext y
    simp only [skew,Pi.add_apply,map_add]
    abel
  rw [h,dc,(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv,map_add]
  rfl

private theorem smul (a : ℝ) {f : E → ℂ} (hf : DifferentiableAt ℝ (skew f) x) :
    dc (skew (a • f)) x = a • dc (skew f) x := by
  have h : skew (a • f) = a • skew f := by
    funext y
    simp only [skew,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,mul_sub]
  rw [h,dc,(hf.hasFDerivAt.const_smul a).fderiv,map_smul]
  rfl

theorem simultaneous [FiniteDimensional ℝ G]
    (hg : ∀ g, ∃ f : E → ℂ, f x = 0 ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ f y ∧ α g y = dc (skew f) y) :
    Nonempty (ParallelPotentials x α) := by
  let b := Module.finBasis ℝ G
  choose f h₀ h using fun i => hg (b i)
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (eventually_all.mpr h)
  let P := b.constr ℝ f
  have he (g : G) : P g x = 0 ∧ ContDiffOn ℝ ∞ (P g) W ∧
      ∀ y ∈ W, α g y = dc (skew (P g)) y := by
    have hm : g ∈ Submodule.span ℝ (range b) := by rw [b.span_eq]; trivial
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      rw [show P (b i) = f i from b.constr_basis ℝ f i]
      exact ⟨h₀ i,fun _ hy => ((hw hy i).1).contDiffWithinAt,fun _ hy => (hw hy i).2⟩
    | zero =>
      rw [map_zero,map_zero]
      refine ⟨rfl,contDiffOn_const,?_⟩
      intro y _
      have hz : skew (0 : E → ℂ) = 0 := by ext; simp [skew]
      simp only [hz,dc,fderiv_zero,Pi.zero_apply,map_zero]
    | add g k _ _ hg hk =>
      rw [map_add,map_add,Pi.add_apply,hg.1,hk.1,add_zero]
      refine ⟨rfl,hg.2.1.add hk.2.1,?_⟩
      intro y hy
      rw [Pi.add_apply,hg.2.2 y hy,hk.2.2 y hy,add
        (((skew_smooth hg.2.1).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
        (((skew_smooth hk.2.1).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))]
    | smul a g _ hg =>
      rw [map_smul,map_smul,Pi.smul_apply,hg.1,smul_zero]
      refine ⟨rfl,hg.2.1.const_smul a,?_⟩
      intro y hy
      rw [Pi.smul_apply,hg.2.2 y hy,smul a
        (((skew_smooth hg.2.1).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))]
  exact ⟨⟨W,ho,hx,P,fun g => (he g).1,fun g => (he g).2.1,fun g => (he g).2.2⟩⟩

end ParallelPotentials
end
end KT3
#print axioms KT3.ParallelPotentials.simultaneous
