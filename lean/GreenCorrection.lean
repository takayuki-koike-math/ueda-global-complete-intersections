import Mathlib.Algebra.Exact.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Proposition 4.1, Step 1. Green correction of a Dolbeault representative

E, F, Z model smooth bundle-valued forms in degrees d−1, d, d+1.
The L² inner products are separate from the topology on smooth forms.
In particular, a statement about the C∞ topology below does not require
the differential operators to be bounded in the L² norm.

The elliptic input is local existence of right inverses on smooth forms
with continuous evaluation as the parameter and argument tend to zero.
The projection identity on exact forms follows from the adjoint identities.
-/

namespace KT3
open scoped InnerProductSpace Topology
open Filter
noncomputable section

/-- The Hermitian form on smooth sections, with no choice of topology. -/
structure L2Pairing (E : Type*) [AddCommGroup E] [Module ℂ E] where
  pair : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ
  symmetry : ∀ x y, (starRingEnd ℂ) (pair y x) = pair x y
  nonneg : ∀ x, 0 ≤ (pair x x).re
  definite : ∀ x, (pair x x).re = 0 → x = 0

variable {E F Z : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup Z] [Module ℂ Z]

/-- An injective map into the L² space induces such a pairing.
The normed space V need not be complete. -/
def L2Pairing.ofEmbedding {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ι : E →ₗ[ℂ] V) (hi : Function.Injective ι) : L2Pairing E where
  pair :=
    { toFun := fun x => (innerₛₗ ℂ (ι x)).comp ι
      map_add' := by
        intro x y
        ext z
        change ⟪ι (x+y), ι z⟫_ℂ = ⟪ι x, ι z⟫_ℂ + ⟪ι y, ι z⟫_ℂ
        rw [map_add, inner_add_left]
      map_smul' := by
        intro c x
        ext z
        change ⟪ι (c • x), ι z⟫_ℂ = (starRingEnd ℂ) c * ⟪ι x, ι z⟫_ℂ
        rw [map_smul, inner_smul_left] }
  symmetry x y := inner_conj_symm (ι x) (ι y)
  nonneg x := inner_self_nonneg (𝕜 := ℂ) (x := ι x)
  definite x hx := by
    change RCLike.re ⟪ι x, ι x⟫_ℂ = 0 at hx
    rw [inner_self_eq_norm_sq] at hx
    apply hi
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Consecutive Dolbeault operators and their formal adjoints.
No closed range, boundedness or Hodge decomposition is assumed. -/
structure DolbeaultComplex (E F Z : Type*)
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup Z] [Module ℂ Z] where
  prev : L2Pairing E
  mid : L2Pairing F
  next : L2Pairing Z
  d : E →ₗ[ℂ] F
  δ : F →ₗ[ℂ] Z
  dStar : F →ₗ[ℂ] E
  δStar : Z →ₗ[ℂ] F
  complex : ∀ x, δ (d x) = 0
  adjoint : ∀ x y, mid.pair (d x) y = prev.pair x (dStar y)
  adjointNext : ∀ y z, next.pair (δ y) z = mid.pair y (δStar z)

namespace DolbeaultComplex
variable (D : DolbeaultComplex E F Z)

def laplacian : F →ₗ[ℂ] F := D.d.comp D.dStar + D.δStar.comp D.δ

theorem laplacian_apply (y : F) :
    D.laplacian y = D.d (D.dStar y) + D.δStar (D.δ y) := rfl

theorem energy (y : F) :
    (D.mid.pair (D.laplacian y) y).re =
      (D.prev.pair (D.dStar y) (D.dStar y)).re + (D.next.pair (D.δ y) (D.δ y)).re := by
  rw [D.laplacian_apply, map_add, LinearMap.add_apply, Complex.add_re,
    D.adjoint, ← D.mid.symmetry (D.δStar (D.δ y)) y, Complex.conj_re, ← D.adjointNext]

theorem harmonic_iff (y : F) :
    D.laplacian y = 0 ↔ D.dStar y = 0 ∧ D.δ y = 0 := by
  constructor
  · intro h
    have he := D.energy y
    rw [h, map_zero, LinearMap.zero_apply, Complex.zero_re] at he
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg
      (D.prev.nonneg _) (D.next.nonneg _)).mp he.symm
    exact ⟨D.prev.definite _ h₁, D.next.definite _ h₂⟩
  · rintro ⟨h₁,h₂⟩
    rw [D.laplacian_apply, h₁, h₂, map_zero, map_zero, add_zero]

/-- Exact and coexact forms are orthogonal. -/
theorem orthogonal (x : E) (z : Z) : D.mid.pair (D.d x) (D.δStar z) = 0 := by
  rw [← D.adjointNext, D.complex, map_zero, LinearMap.zero_apply]

/-- The operator d with range in the cocycles. -/
def toCycles : E →ₗ[ℂ] LinearMap.ker D.δ :=
  D.d.codRestrict _ fun x => LinearMap.mem_ker.mpr (D.complex x)

/-- If the middle cohomology vanishes, the degree-d Laplacian has
trivial kernel. The geometric model of the cohomology is an input. -/
theorem laplacian_injective {W : Type*} [AddCommGroup W] [Module ℂ W]
    (classOf : LinearMap.ker D.δ →ₗ[ℂ] W) (he : Function.Exact D.toCycles classOf)
    (hw : Subsingleton W) : Function.Injective D.laplacian := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  obtain ⟨hstar,hδ⟩ := (D.harmonic_iff y).mp hy
  let c : LinearMap.ker D.δ := ⟨y,LinearMap.mem_ker.mpr hδ⟩
  obtain ⟨x,hx⟩ := (he c).mp (hw.elim _ _)
  have hxy : D.d x = y := congrArg Subtype.val hx
  apply D.mid.definite
  rw [← hxy, D.adjoint, hxy, hstar, map_zero, Complex.zero_re]

/-- Only a right inverse on smooth forms is required. -/
def IsGreen (G : F →ₗ[ℂ] F) : Prop := Function.RightInverse G D.laplacian

theorem green_exact {G : F →ₗ[ℂ] F} (hG : D.IsGreen G) (x : E) :
    D.d (D.dStar (G (D.d x))) = D.d x := by
  let y := G (D.d x)
  have hy : D.d (D.dStar y) + D.δStar (D.δ y) = D.d x := hG (D.d x)
  have he : D.d (x - D.dStar y) = D.δStar (D.δ y) := by
    rw [map_sub, ← hy, add_sub_cancel_left]
  have horth := D.orthogonal (x - D.dStar y) (D.δ y)
  rw [he] at horth
  have hz := D.mid.definite (D.δStar (D.δ y)) (by rw [horth, Complex.zero_re])
  rw [hz, add_zero] at hy
  exact hy

/-- Correction of the fixed representative by the deformed Green operator. -/
def correct (G : F →ₗ[ℂ] F) (σ : E) := σ - D.dStar (G (D.d σ))

theorem correct_closed {G : F →ₗ[ℂ] F} (hG : D.IsGreen G) (σ : E) :
    D.d (D.correct G σ) = 0 := by
  rw [correct, map_sub, D.green_exact hG, sub_self]

theorem correct_eq_of_closed (G : F →ₗ[ℂ] F) {σ : E} (h : D.d σ = 0) :
    D.correct G σ = σ := by
  rw [correct, h, map_zero, map_zero, sub_zero]

section Deformation
variable {A : Type*} [TopologicalSpace E] [IsTopologicalAddGroup E] [TopologicalSpace F]
  [TopologicalSpace A] [Zero A]
  (C : A → DolbeaultComplex E F Z)

/-- We only require this PDE input near a = 0, and only once injectivity
at zero is known. Outside this neighborhood G may be extended arbitrarily.
The topology on F is the smooth topology in the intended application. -/
def LocalGreenExistence : Prop :=
  Function.Injective (C 0).laplacian →
    ∃ G : A → F →ₗ[ℂ] F, (∀ᶠ a in 𝓝 0, (C a).IsGreen (G a)) ∧
      ContinuousAt (fun p : A × F => G p.1 p.2) (0, 0)

/-- Convergence of the correction uses only joint continuity at (0,0),
not uniform operator bounds on the spaces of smooth forms. -/
theorem tendsto_correct (σ : E) (G : A → F →ₗ[ℂ] F)
    (hd : Tendsto (fun a => (C a).d σ) (𝓝 0) (𝓝 0))
    (hG : ContinuousAt (fun p : A × F => G p.1 p.2) (0, 0))
    (hstar : ContinuousAt (fun p : A × F => (C p.1).dStar p.2) (0, 0)) :
    Tendsto (fun a => (C a).correct (G a) σ) (𝓝 0) (𝓝 σ) := by
  have hg : Tendsto (fun a => G a ((C a).d σ)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, map_zero] using
      hG.tendsto.comp (tendsto_id.prodMk_nhds hd)
  have hs : Tendsto (fun a => (C a).dStar (G a ((C a).d σ))) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, map_zero] using
      hstar.tendsto.comp (tendsto_id.prodMk_nhds hg)
  simpa only [correct, sub_zero] using (tendsto_const_nhds (x := σ)).sub hs

/-- Deform any fixed closed representative. The class map identifies
boundaries among cocycles, and W is the group that vanishes in Lemma 4.3.
A zero harmonic kernel is deduced before invoking the elliptic input. -/
theorem deformation {W : Type*} [AddCommGroup W] [Module ℂ W]
    (classOf : LinearMap.ker (C 0).δ →ₗ[ℂ] W)
    (he : Function.Exact (C 0).toCycles classOf) (hw : Subsingleton W)
    (hPDE : LocalGreenExistence C) (σ : E) (hσ : (C 0).d σ = 0)
    (hd : Tendsto (fun a => (C a).d σ) (𝓝 0) (𝓝 0))
    (hstar : ContinuousAt (fun p : A × F => (C p.1).dStar p.2) (0, 0)) :
    ∃ s : A → E, s 0 = σ ∧ (∀ᶠ a in 𝓝 0, (C a).d (s a) = 0) ∧
      Tendsto s (𝓝 0) (𝓝 σ) := by
  obtain ⟨G,hG,hc⟩ := hPDE ((C 0).laplacian_injective classOf he hw)
  exact ⟨fun a => (C a).correct (G a) σ, (C 0).correct_eq_of_closed _ hσ,
    hG.mono (fun a ha => (C a).correct_closed ha σ), tendsto_correct C σ G hd hc hstar⟩

end Deformation

section Twist
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]

/-- A conjugate-linear twist in a finite-dimensional complex parameter
is continuous even for the smooth topology on the target. -/
theorem continuous_twist (B : A →ₗ⋆[ℂ] F) : Continuous B := by
  let b := Module.finBasis ℂ A
  have h (a : A) : B a = ∑ i, (starRingEnd ℂ) (b.coord i a) • B (b i) := by
    calc
      B a = B (∑ i, (b.repr a) i • b i) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum, B.map_smulₛₗ, Module.Basis.coord_apply]
  rw [show ⇑B = fun a => ∑ i, (starRingEnd ℂ) (b.coord i a) • B (b i) from funext h]
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_conj.comp (b.coord i).continuous_of_finiteDimensional).smul
      continuous_const

/-- In the application B a is the wedge of the conjugate of the lifted
parameter with the fixed representative. Its convergence is derived from
conjugate linearity, with no continuity assumption on B. -/
theorem tendsto_twisted_d (C : A → DolbeaultComplex E F Z)
    (σ : E) (hσ : (C 0).d σ = 0) (B : A →ₗ⋆[ℂ] F)
    (twist : ∀ᶠ a in 𝓝 0, (C a).d σ = (C 0).d σ - B a) :
    Tendsto (fun a => (C a).d σ) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun a => (C 0).d σ - B a) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero, sub_zero, hσ] using
      (tendsto_const_nhds (x := (C 0).d σ)).sub ((continuous_twist B).tendsto 0)
  exact h.congr' (twist.mono fun _ ha => ha.symm)

variable [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Step 1 with a conjugate-linear twist, for instance on C∞ spaces.
The remaining analytic assumptions are local Green existence with
joint continuity at zero, and joint continuity of the adjoint at zero. -/
theorem deformation_twisted (C : A → DolbeaultComplex E F Z)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (classOf : LinearMap.ker (C 0).δ →ₗ[ℂ] W)
    (he : Function.Exact (C 0).toCycles classOf) (hw : Subsingleton W)
    (hPDE : LocalGreenExistence C) (σ : E) (hσ : (C 0).d σ = 0)
    (B : A →ₗ⋆[ℂ] F) (twist : ∀ᶠ a in 𝓝 0, (C a).d σ = (C 0).d σ - B a)
    (hstar : ContinuousAt (fun p : A × F => (C p.1).dStar p.2) (0, 0)) :
    ∃ s : A → E, s 0 = σ ∧ (∀ᶠ a in 𝓝 0, (C a).d (s a) = 0) ∧
      Tendsto s (𝓝 0) (𝓝 σ) :=
  deformation C classOf he hw hPDE σ hσ (tendsto_twisted_d C σ hσ B twist) hstar

end Twist
end DolbeaultComplex
end
end KT3

#print axioms KT3.L2Pairing.ofEmbedding
#print axioms KT3.DolbeaultComplex.energy
#print axioms KT3.DolbeaultComplex.harmonic_iff
#print axioms KT3.DolbeaultComplex.orthogonal
#print axioms KT3.DolbeaultComplex.laplacian_injective
#print axioms KT3.DolbeaultComplex.green_exact
#print axioms KT3.DolbeaultComplex.correct_closed
#print axioms KT3.DolbeaultComplex.correct_eq_of_closed
#print axioms KT3.DolbeaultComplex.tendsto_correct
#print axioms KT3.DolbeaultComplex.deformation
#print axioms KT3.DolbeaultComplex.continuous_twist
#print axioms KT3.DolbeaultComplex.tendsto_twisted_d
#print axioms KT3.DolbeaultComplex.deformation_twisted
