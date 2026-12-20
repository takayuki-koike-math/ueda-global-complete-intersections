import GreenCorrection
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Green operators from a Sobolev scale, Proposition 4.1, Step 1

At a fixed Sobolev order the Laplacian goes from U to V, typically
H^(s+2) to H^s. These may be different Banach spaces. The inverse
is continuous in operator norm wherever an isomorphism exists.
-/

namespace KT3.DolbeaultComplex
open Filter Topology
open scoped Topology
noncomputable section

section Banach
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]

/-- Reduce inversion of maps between different spaces to inversion
at the identity in the Banach algebra of endomorphisms of U. -/
theorem continuousAt_banach_inverse {L : U →L[ℂ] V} (hi : L.IsInvertible) :
    ContinuousAt (fun T : U →L[ℂ] V => T.inverse) L := by
  obtain ⟨e,rfl⟩ := hi
  let S : V →L[ℂ] U := e.symm.toContinuousLinearMap
  have h : S.comp e.toContinuousLinearMap = 1 := by
    ext x
    exact e.symm_apply_apply x
  have hc : ContinuousAt (fun T : U →L[ℂ] V => S.comp T) e.toContinuousLinearMap :=
    continuousAt_const.clm_comp continuousAt_id
  have hr : ContinuousAt Ring.inverse (S.comp e.toContinuousLinearMap) := by
    rw [h]
    exact NormedRing.inverse_continuousAt (1 : (U →L[ℂ] U)ˣ)
  have hfun : (fun T : U →L[ℂ] V => T.inverse) =
      fun T => (Ring.inverse (S.comp T)).comp S :=
    funext (ContinuousLinearMap.inverse_eq_ringInverse e)
  rw [hfun]
  exact (hr.comp hc).clm_comp continuousAt_const

theorem banach_inverse {A : Type*} [TopologicalSpace A] {a : A}
    {L : A → U →L[ℂ] V} (hc : ContinuousAt L a) (hi : (L a).IsInvertible) :
    (∀ᶠ b in 𝓝 a, (L b).IsInvertible) ∧
    ContinuousAt (fun b => (L b).inverse) a :=
  ⟨hc.eventually hi.eventually_nhds, (continuousAt_banach_inverse hi).comp hc⟩

end Banach

section Flat
variable {A U V P Q : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [FiniteDimensional ℂ A] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- For a flat twist the two differentials change conjugate-linearly
and their formal adjoints change linearly. Only the bounded realizations
at the specified Sobolev orders are inputs. P and Q are the intermediate
spaces of forms in degrees d−1 and d+1, both at order s+1. -/
theorem continuous_flat_laplacian
    (d : P →L[ℂ] V) (dStar : U →L[ℂ] P) (δ : U →L[ℂ] Q) (δStar : Q →L[ℂ] V)
    (b : A →ₗ⋆[ℂ] P →L[ℂ] V) (bStar : A →ₗ[ℂ] U →L[ℂ] P)
    (c : A →ₗ⋆[ℂ] U →L[ℂ] Q) (cStar : A →ₗ[ℂ] Q →L[ℂ] V) :
    Continuous (fun a => (d - b a).comp (dStar - bStar a) +
      (δStar - cStar a).comp (δ - c a)) :=
  ((continuous_const.sub (continuous_twist b)).clm_comp
    (continuous_const.sub bStar.continuous_of_finiteDimensional)).add
    ((continuous_const.sub cStar.continuous_of_finiteDimensional).clm_comp
      (continuous_const.sub (continuous_twist c)))

end Flat

variable {E F Z : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace F]

/-- A single order of the Sobolev scale. The maps from smooth sections
are continuous for the original topology on F. The operator L realizes
the smooth Laplacian, locally in the parameter. -/
structure SobolevModel {A : Type*} [TopologicalSpace A] [Zero A]
    (C : A → DolbeaultComplex E F Z) (U V : Type*)
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V] where
  dom : F →L[ℂ] U
  cod : F →L[ℂ] V
  faithful : Function.Injective cod
  L : A → U →L[ℂ] V
  continuous : ContinuousAt L 0
  compatible : ∀ᶠ a in 𝓝 0, ∀ x, L a (dom x) = cod ((C a).laplacian x)

namespace SobolevModel

variable {A U V : Type*} [TopologicalSpace A] [Zero A]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {C : A → DolbeaultComplex E F Z} (M : SobolevModel C U V)

/-- Elliptic regularity for smooth data. No norm bounds or continuity
of the solution operator on smooth sections are included. -/
def RegularAt (a : A) : Prop :=
  ∀ (u : U) (y : F), M.L a u = M.cod y → ∃ x : F, M.dom x = u

/-- Optional route to the initial isomorphism. Regularity of the kernel
and the index-zero implication at the single parameter 0 suffice. -/
theorem invertible_zero [CompleteSpace U] [CompleteSpace V]
    (hreg : ∀ u, M.L 0 u = 0 → ∃ x : F, M.dom x = u)
    (hFredholm : Function.Injective (M.L 0) → Function.Surjective (M.L 0))
    (hi : Function.Injective (C 0).laplacian) : (M.L 0).IsInvertible := by
  have hk : LinearMap.ker (M.L 0).toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change M.L 0 u = 0 at hu
    obtain ⟨x,rfl⟩ := hreg u hu
    rw [M.compatible.self_of_nhds x] at hu
    have hz : x = 0 := hi ((M.faithful (hu.trans (map_zero M.cod).symm)).trans
      (map_zero (C 0).laplacian).symm)
    rw [hz, map_zero]
  have hs : LinearMap.range (M.L 0).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (hFredholm (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective (M.L 0) hk hs, rfl⟩

/-- Regularity at one fixed Sobolev order suffices to lift the local
Banach inverse to a linear right inverse on smooth forms. -/
theorem smooth_green [CompleteSpace U] (hi : (M.L 0).IsInvertible)
    (hr : ∀ᶠ a in 𝓝 0, M.RegularAt a) :
    ∃ G : A → F →ₗ[ℂ] F, ∀ᶠ a in 𝓝 0, (C a).IsGreen (G a) := by
  classical
  have h : ∀ᶠ a in 𝓝 0, ∃ g : F →ₗ[ℂ] F, (C a).IsGreen g := by
    filter_upwards [(banach_inverse M.continuous hi).1, M.compatible, hr] with a ha hc hreg
    have hs : Function.Surjective (C a).laplacian := by
      intro y
      obtain ⟨u,hu⟩ := ha.surjective (M.cod y)
      obtain ⟨x,rfl⟩ := hreg u y hu
      exact ⟨x,M.faithful ((hc x).symm.trans hu)⟩
    obtain ⟨g,hg⟩ := (C a).laplacian.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hs)
    exact ⟨g, fun y => LinearMap.congr_fun hg y⟩
  refine ⟨fun a => if e : ∃ g, (C a).IsGreen g then e.choose else 0, ?_⟩
  filter_upwards [h] with a ha
  rw [dite_eq_left ha]
  exact ha.choose_spec

/-- Any right inverse on smooth sections must agree at this order
with the Banach inverse. The parameter neighborhood can depend on
the Sobolev order. -/
theorem continuous_green [CompleteSpace U] (hi : (M.L 0).IsInvertible)
    {G : A → F →ₗ[ℂ] F} (hG : ∀ᶠ a in 𝓝 0, (C a).IsGreen (G a)) :
    ContinuousAt (fun p : A × F => M.dom (G p.1 p.2)) (0,0) := by
  obtain ⟨hinv,hcont⟩ := banach_inverse M.continuous hi
  have hL : ContinuousAt (fun p : A × F => (M.L p.1).inverse) (0,0) :=
    hcont.comp_of_eq continuousAt_fst rfl
  have hV : ContinuousAt (fun p : A × F => M.cod p.2) (0,0) :=
    M.cod.continuous.continuousAt.comp continuousAt_snd
  apply (hL.clm_apply hV).congr
  have hp : Tendsto (@Prod.fst A F) (𝓝 (0,0)) (𝓝 0) := continuousAt_fst
  filter_upwards [hp.eventually hinv, hp.eventually M.compatible,
    hp.eventually hG] with p h₁ h₂ h₃
  apply h₁.inverse_apply_eq.mpr
  rw [h₂, h₃ p.2]
end SobolevModel


section Adjoint

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

/-- In the smooth topology the adjoint of a conjugate-linear twist
depends linearly on the parameter. Continuity of each fixed direction
and of the untwisted adjoint suffices for joint continuity. -/
theorem continuous_flat_adjoint (C : A → DolbeaultComplex E F Z)
    (h₀ : Continuous (C 0).dStar) (T : A →ₗ[ℂ] F →ₗ[ℂ] E)
    (hc : ∀ a, Continuous (T a))
    (ht : ∀ᶠ a in 𝓝 0, (C a).dStar = (C 0).dStar - T a) :
    ContinuousAt (fun p : A × F => (C p.1).dStar p.2) (0,0) := by
  let b := Module.finBasis ℂ A
  have hT : Continuous (fun p : A × F => T p.1 p.2) := by
    have e : (fun p : A × F => T p.1 p.2) =
        fun p => ∑ i, b.coord i p.1 • T (b i) p.2 := by
      funext p
      calc
        T p.1 p.2 = T (∑ i, b.repr p.1 i • b i) p.2 := by rw [b.sum_repr]
        _ = _ := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            Module.Basis.coord_apply]
    rw [e]
    exact continuous_finsetSum _ fun i _ =>
      ((b.coord i).continuous_of_finiteDimensional.comp continuous_fst).smul
        ((hc (b i)).comp continuous_snd)
  apply ((h₀.comp continuous_snd).sub hT).continuousAt.congr
  have hp : Tendsto (@Prod.fst A F) (𝓝 (0,0)) (𝓝 0) := continuousAt_fst
  filter_upwards [hp.eventually ht] with p he
  rw [he]
  rfl

end Adjoint

section Scale
variable {S : Type*} {U V : S → Type*}
  [∀ s, NormedAddCommGroup (U s)] [∀ s, NormedSpace ℂ (U s)] [∀ s, CompleteSpace (U s)]
  [∀ s, NormedAddCommGroup (V s)] [∀ s, NormedSpace ℂ (V s)]

/-- The smooth topology is induced by a family of Sobolev norms.
We use regularity near 0 at just one order. At each other order we
only use the initial isomorphism and continuity in operator norm.
No intersection of infinitely many parameter neighborhoods is needed. -/
theorem local_green_of_sobolev {A : Type*} [TopologicalSpace A] [Zero A]
    {C : A → DolbeaultComplex E F Z} (M : ∀ s, SobolevModel C (U s) (V s))
    (top : IsInducing (fun x : F => fun s => (M s).dom x))
    (base : Function.Injective (C 0).laplacian → ∀ s, ((M s).L 0).IsInvertible)
    (s₀ : S) (reg : ∀ᶠ a in 𝓝 0, (M s₀).RegularAt a) :
    LocalGreenExistence C := by
  intro hi
  obtain ⟨G,hG⟩ := (M s₀).smooth_green (base hi s₀) reg
  refine ⟨G,hG,top.continuousAt_iff.mpr (continuousAt_pi.mpr ?_)⟩
  exact fun s => (M s).continuous_green (base hi s) hG

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Green correction with the elliptic inputs separated from the
conclusions about existence and continuity of the deformed inverse.
The initial isomorphisms may come from `SobolevModel.invertible_zero`. -/
theorem deformation_sobolev (C : A → DolbeaultComplex E F Z)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (classOf : LinearMap.ker (C 0).δ →ₗ[ℂ] W)
    (he : Function.Exact (C 0).toCycles classOf) (hw : Subsingleton W)
    (M : ∀ s, SobolevModel C (U s) (V s))
    (top : IsInducing (fun x : F => fun s => (M s).dom x))
    (base : Function.Injective (C 0).laplacian → ∀ s, ((M s).L 0).IsInvertible)
    (s₀ : S) (reg : ∀ᶠ a in 𝓝 0, (M s₀).RegularAt a)
    (σ : E) (hσ : (C 0).d σ = 0) (B : A →ₗ⋆[ℂ] F)
    (twist : ∀ᶠ a in 𝓝 0, (C a).d σ = (C 0).d σ - B a)
    (hstar : ContinuousAt (fun p : A × F => (C p.1).dStar p.2) (0,0)) :
    ∃ t : A → E, t 0 = σ ∧ (∀ᶠ a in 𝓝 0, (C a).d (t a) = 0) ∧
      Tendsto t (𝓝 0) (𝓝 σ) :=
  deformation_twisted C classOf he hw
    (local_green_of_sobolev M top base s₀ reg) σ hσ B twist hstar

/-- One version with only the kernel regularity and the index-zero
implication at the initial parameter, plus regularity for smooth data
near zero at one order. The jointly continuous adjoint family is derived
from the twist formula on smooth sections. -/
theorem deformation_flat [∀ s, CompleteSpace (V s)] [ContinuousSMul ℂ E]
    (C : A → DolbeaultComplex E F Z)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (classOf : LinearMap.ker (C 0).δ →ₗ[ℂ] W)
    (he : Function.Exact (C 0).toCycles classOf) (hw : Subsingleton W)
    (M : ∀ s, SobolevModel C (U s) (V s))
    (top : IsInducing (fun x : F => fun s => (M s).dom x))
    (kernel : ∀ s u, (M s).L 0 u = 0 → ∃ x : F, (M s).dom x = u)
    (fredholm : ∀ s, Function.Injective ((M s).L 0) → Function.Surjective ((M s).L 0))
    (s₀ : S) (reg : ∀ᶠ a in 𝓝 0, (M s₀).RegularAt a)
    (σ : E) (hσ : (C 0).d σ = 0) (B : A →ₗ⋆[ℂ] F)
    (twist : ∀ᶠ a in 𝓝 0, (C a).d σ = (C 0).d σ - B a)
    (h₀ : Continuous (C 0).dStar) (T : A →ₗ[ℂ] F →ₗ[ℂ] E)
    (hc : ∀ a, Continuous (T a))
    (ht : ∀ᶠ a in 𝓝 0, (C a).dStar = (C 0).dStar - T a) :
    ∃ t : A → E, t 0 = σ ∧ (∀ᶠ a in 𝓝 0, (C a).d (t a) = 0) ∧
      Tendsto t (𝓝 0) (𝓝 σ) :=
  deformation_sobolev C classOf he hw M top
    (fun hi s => (M s).invertible_zero (kernel s) (fredholm s) hi)
    s₀ reg σ hσ B twist (continuous_flat_adjoint C h₀ T hc ht)

end Scale
end
end KT3.DolbeaultComplex

#print axioms KT3.DolbeaultComplex.continuousAt_banach_inverse
#print axioms KT3.DolbeaultComplex.banach_inverse
#print axioms KT3.DolbeaultComplex.continuous_flat_laplacian
#print axioms KT3.DolbeaultComplex.SobolevModel.invertible_zero
#print axioms KT3.DolbeaultComplex.SobolevModel.smooth_green
#print axioms KT3.DolbeaultComplex.SobolevModel.continuous_green
#print axioms KT3.DolbeaultComplex.local_green_of_sobolev
#print axioms KT3.DolbeaultComplex.deformation_sobolev
#print axioms KT3.DolbeaultComplex.continuous_flat_adjoint
#print axioms KT3.DolbeaultComplex.deformation_flat
