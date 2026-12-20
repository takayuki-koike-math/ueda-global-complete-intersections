import Mathlib.Algebra.Exact.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The exact sequences and residue pairing in Lemmas 4.3 and 4.4

`F, H` model holomorphic one-forms on X and Y, and `X₁, Y₁` model
the corresponding first cohomology groups of the structure sheaves.
Hodge conjugation takes a holomorphic one-form a to the class of its
complex conjugate. The Serre pairings are complex bilinear.

The geometric sources of exactness, the Hodge identifications, Serre
duality, their naturality, and injectivity on holomorphic one-forms
are inputs. The restriction image, both vanishings, the annihilator
description and a normalized residue are derived below.
-/

namespace KT3
open scoped InnerProductSpace
noncomputable section

variable {F H X₁ Y₁ : Type*}
  [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup X₁] [Module ℂ X₁] [AddCommGroup Y₁] [Module ℂ Y₁]
  {A : Submodule ℂ H}

/-- The two restriction maps and the commutative square of Hodge
identifications. Injectivity is only needed for the vanishing argument. -/
structure HodgeRestriction (F H X₁ Y₁ : Type*)
    [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup X₁] [Module ℂ X₁] [AddCommGroup Y₁] [Module ℂ Y₁]
    (A : Submodule ℂ H) where
  forms : F →ₗ[ℂ] H
  classes : X₁ →ₗ[ℂ] Y₁
  hodgeX : F ≃ₗ⋆[ℂ] X₁
  hodgeY : H ≃ₗ⋆[ℂ] Y₁
  image : LinearMap.range forms = A
  naturality : ∀ a, classes (hodgeX a) = hodgeY (forms a)

namespace HodgeRestriction
variable (R : HodgeRestriction F H X₁ Y₁ A)

theorem classes_injective (hi : Function.Injective R.forms) :
    Function.Injective R.classes := by
  intro x y h
  obtain ⟨a,rfl⟩ := R.hodgeX.surjective x
  obtain ⟨b,rfl⟩ := R.hodgeX.surjective y
  rw [R.naturality, R.naturality] at h
  exact congrArg R.hodgeX (hi (R.hodgeY.injective h))

theorem classes_range :
    LinearMap.range R.classes = A.map R.hodgeY.toLinearMap := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := R.hodgeX.surjective x
    exact ⟨R.forms a, R.image.le (LinearMap.mem_range.mpr ⟨a,rfl⟩), (R.naturality a).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp (R.image.ge hb)
    exact ⟨R.hodgeX a, R.naturality a⟩

/-- Once the geometric restriction is injective, the lift used to
construct the flat bundle is unique. -/
theorem unique_lift (hi : Function.Injective R.forms) {a : H} (ha : a ∈ A) :
    ∃! b, R.forms b = a := by
  rw [← R.image, LinearMap.mem_range] at ha
  obtain ⟨b,rfl⟩ := ha
  exact ⟨b,rfl,fun c hc => hi hc⟩

/-- Lemma 4.3, after the geometric proof of injectivity on one-forms.
The sequence starts in degree zero, where surjectivity follows from
connectedness. Here I models H¹(X,O(−Y)) and W models Hᵈ(X,Kₓ(Y)). -/
theorem vanishing {X₀ Y₀ I W : Type*}
    [AddCommGroup X₀] [Module ℂ X₀] [AddCommGroup Y₀] [Module ℂ Y₀]
    [AddCommGroup I] [Module ℂ I] [AddCommGroup W] [Module ℂ W]
    (hi : Function.Injective R.forms)
    (r : X₀ →ₗ[ℂ] Y₀) (δ : Y₀ →ₗ[ℂ] I) (j : I →ₗ[ℂ] X₁)
    (hs : Function.Surjective r) (h₀ : Function.Exact r δ)
    (h₁ : Function.Exact δ j) (h₂ : Function.Exact j R.classes)
    (serre : W →ₗ[ℂ] Module.Dual ℂ I) (hserre : serre.Nondegenerate) :
    Subsingleton I ∧ Subsingleton W := by
  have hz (i : I) : i = 0 := by
    have hj : j i = 0 := R.classes_injective hi
      ((h₂.apply_apply_eq_zero i).trans (map_zero R.classes).symm)
    obtain ⟨y,rfl⟩ := (h₁ i).mp hj
    obtain ⟨x,rfl⟩ := hs y
    exact h₀.apply_apply_eq_zero x
  have hw (w : W) : w = 0 := hserre.1 w fun i => by rw [hz i, map_zero]
  exact ⟨⟨fun x y => (hz x).trans (hz y).symm⟩,
    ⟨fun x y => (hw x).trans (hw y).symm⟩⟩
end HodgeRestriction

/-- L models Hᵈ⁻¹(X,Kₓ(Y)), K models Hᵈ⁻¹(Y,Kᵧ), and T models Hᵈ(X,Kₓ).
Naturality is stated on the cohomology classes, before Hodge conjugation. -/
structure ResidueDuality (X₁ Y₁ L K T : Type*)
    [AddCommGroup X₁] [Module ℂ X₁] [AddCommGroup Y₁] [Module ℂ Y₁]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup K] [Module ℂ K]
    [AddCommGroup T] [Module ℂ T] (r : X₁ →ₗ[ℂ] Y₁) where
  residue : L →ₗ[ℂ] K
  boundary : K →ₗ[ℂ] T
  exactness : Function.Exact residue boundary
  serreX : T →ₗ[ℂ] Module.Dual ℂ X₁
  serreY : K →ₗ[ℂ] Module.Dual ℂ Y₁
  nondegX : serreX.Nondegenerate
  nondegY : serreY.Nondegenerate
  naturality : ∀ η x, serreX (boundary η) x = serreY η (r x)

variable {L K T : Type*} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup K] [Module ℂ K] [AddCommGroup T] [Module ℂ T]
  {r : X₁ →ₗ[ℂ] Y₁}

namespace ResidueDuality
variable (D : ResidueDuality X₁ Y₁ L K T r)

/-- The final surjection in the residue exact sequence follows by
taking W to be the second vanishing group in Lemma 4.3. -/
theorem boundary_surjective {W : Type*} [AddCommGroup W] [Module ℂ W]
    (next : T →ₗ[ℂ] W) (he : Function.Exact D.boundary next) (hw : Subsingleton W) :
    Function.Surjective D.boundary := fun t => (he t).mp (hw.elim _ _)

/-- A class is a residue exactly when its Serre functional kills the
restricted classes. This only needs exactness at K. -/
theorem mem_range_iff (η : K) :
    η ∈ LinearMap.range D.residue ↔
    D.serreY η ∈ (LinearMap.range r).dualAnnihilator := by
  rw [← D.exactness.linearMap_ker_eq, LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hy
    rw [← D.naturality, h, map_zero, LinearMap.zero_apply]
  · intro h
    apply D.nondegX.1
    intro x
    rw [D.naturality]
    exact h _ (LinearMap.mem_range.mpr ⟨x,rfl⟩)

/-- Finite dimensionality turns right separation into surjectivity
onto the full dual. -/
theorem serreY_surjective [FiniteDimensional ℂ Y₁] : Function.Surjective D.serreY := by
  have hz : (LinearMap.range D.serreY).dualCoannihilator = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    exact D.nondegY.2 y fun η => (Submodule.mem_dualCoannihilator y).mp hy _
      (LinearMap.mem_range.mpr ⟨η,rfl⟩)
  apply LinearMap.range_eq_top.mp
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range D.serreY),
    hz, Submodule.dualAnnihilator_bot]

/-- The residue image as a subspace of the dual of H¹(Y,O). -/
theorem range_eq [FiniteDimensional ℂ Y₁] :
    LinearMap.range (D.serreY.comp D.residue) = (LinearMap.range r).dualAnnihilator := by
  ext φ
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨ξ,rfl⟩
    exact (D.mem_range_iff _).mp (LinearMap.mem_range.mpr ⟨ξ,rfl⟩)
  · intro hφ
    obtain ⟨η,rfl⟩ := D.serreY_surjective φ
    obtain ⟨ξ,rfl⟩ := LinearMap.mem_range.mp ((D.mem_range_iff η).mpr hφ)
    exact ⟨ξ,rfl⟩
end ResidueDuality

namespace HodgeRestriction
variable (R : HodgeRestriction F H X₁ Y₁ A)
  (D : ResidueDuality X₁ Y₁ L K T R.classes)

/-- The first inner product argument is conjugate-linear. Composing it
with inverse Hodge conjugation produces a *linear* functional on H¹(Y,O). -/
def testFunctional (v : H) : Module.Dual ℂ Y₁ where
  toFun y := ⟪R.hodgeY.symm y, v⟫_ℂ
  map_add' y z := by rw [map_add, inner_add_left]
  map_smul' c y := by
    rw [R.hodgeY.symm.map_smulₛₗ, inner_smul_left]
    simp

@[simp] theorem testFunctional_hodge (v a : H) :
    R.testFunctional v (R.hodgeY a) = ⟪a, v⟫_ℂ := by
  change ⟪R.hodgeY.symm (R.hodgeY a), v⟫_ℂ = _
  rw [R.hodgeY.symm_apply_apply]

theorem testFunctional_mem_iff (v : H) :
    R.testFunctional v ∈ (A.map R.hodgeY.toLinearMap).dualAnnihilator ↔ v ∈ Aᗮ := by
  rw [Submodule.mem_dualAnnihilator, Submodule.mem_orthogonal]
  constructor
  · intro h a ha
    rw [← R.testFunctional_hodge v a]
    exact h _ (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h y hy
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hy
    exact (R.testFunctional_hodge v a).trans (h a ha)

variable [FiniteDimensional ℂ H]

/-- The residue image is precisely the annihilator of the conjugate of A. -/
theorem residue_range :
    LinearMap.range (D.serreY.comp D.residue) =
      (A.map R.hodgeY.toLinearMap).dualAnnihilator := by
  let : FiniteDimensional ℂ Y₁ :=
    Module.Finite.of_surjective R.hodgeY.toLinearMap R.hodgeY.surjective
  exact D.range_eq.trans (congrArg Submodule.dualAnnihilator R.classes_range)

/-- The whole functional on one-forms can be prescribed by any v in Aᗮ. -/
theorem residue_inner {v : H} (hv : v ∈ Aᗮ) :
    ∃ ξ : L, ∀ a : H, D.serreY (D.residue ξ) (R.hodgeY a) = ⟪a, v⟫_ℂ := by
  have ht := (R.testFunctional_mem_iff v).mpr hv
  rw [← R.residue_range D, LinearMap.mem_range] at ht
  obtain ⟨ξ,hξ⟩ := ht
  refine ⟨ξ, fun a => ?_⟩
  exact (congrArg (fun φ : Module.Dual ℂ Y₁ => φ (R.hodgeY a)) hξ).trans
    (R.testFunctional_hodge v a)

/-- Lemma 4.4 at the level of cohomology. -/
theorem residue_pairing {v : H} (hv : v ∈ Aᗮ) (hunit : ‖v‖ = 1) :
    ∃ ξ : L, D.serreY (D.residue ξ) (R.hodgeY v) = 1 := by
  obtain ⟨ξ,hξ⟩ := R.residue_inner D hv
  exact ⟨ξ, by rw [hξ v, inner_self_eq_norm_sq_to_K, hunit]; simp⟩

/-- For closed Dolbeault representatives, assume the usual integral
formula for Serre duality. The form in the first slot of the integral
is the complex conjugate of v, represented by hodgeY v. -/
theorem residue_representatives {Ω : Type*} (classOf : Ω → K)
    (integral : H → Ω → ℂ)
    (formula : ∀ a θ, integral a θ = D.serreY (classOf θ) (R.hodgeY a))
    {v : H} (hv : v ∈ Aᗮ) (hunit : ‖v‖ = 1) :
    ∃ ξ : L, ∀ θ, classOf θ = D.residue ξ → integral v θ = 1 := by
  obtain ⟨ξ,hξ⟩ := R.residue_pairing D hv hunit
  exact ⟨ξ, fun θ hθ => by rw [formula, hθ, hξ]⟩

/-- It suffices to know the integral formula for one representative of
each class, together with Stokes vanishing on exact forms. Here Ω models
closed forms and `integral` is integration against the fixed conjugate of v.
The conclusion also produces an actual representative. -/
theorem residue_of_stokes {B Ω : Type*}
    [AddCommGroup B] [Module ℂ B] [AddCommGroup Ω] [Module ℂ Ω]
    {v : H} (hv : v ∈ Aᗮ) (hunit : ‖v‖ = 1)
    (dbar : B →ₗ[ℂ] Ω) (classOf : Ω →ₗ[ℂ] K) (integral : Ω →ₗ[ℂ] ℂ)
    (he : Function.Exact dbar classOf) (stokes : ∀ β, integral (dbar β) = 0)
    (formula : ∀ c, ∃ θ, classOf θ = c ∧ integral θ = D.serreY c (R.hodgeY v)) :
    ∃ ξ : L, ∃ θ₀, classOf θ₀ = D.residue ξ ∧
      ∀ θ, classOf θ = D.residue ξ → integral θ = 1 := by
  obtain ⟨ξ,hξ⟩ := R.residue_pairing D hv hunit
  obtain ⟨θ₀,h₀,hint⟩ := formula (D.residue ξ)
  refine ⟨ξ,θ₀,h₀,fun θ hθ => ?_⟩
  obtain ⟨β,hβ⟩ := (he (θ-θ₀)).mp (by rw [map_sub, hθ, h₀, sub_self])
  have hz := stokes β
  rw [hβ, map_sub] at hz
  exact (sub_eq_zero.mp hz).trans (hint.trans hξ)

end HodgeRestriction
end
end KT3

#print axioms KT3.HodgeRestriction.classes_injective
#print axioms KT3.HodgeRestriction.classes_range
#print axioms KT3.HodgeRestriction.unique_lift
#print axioms KT3.HodgeRestriction.vanishing
#print axioms KT3.ResidueDuality.boundary_surjective
#print axioms KT3.ResidueDuality.mem_range_iff
#print axioms KT3.ResidueDuality.serreY_surjective
#print axioms KT3.ResidueDuality.range_eq
#print axioms KT3.HodgeRestriction.testFunctional_hodge
#print axioms KT3.HodgeRestriction.testFunctional_mem_iff
#print axioms KT3.HodgeRestriction.residue_range
#print axioms KT3.HodgeRestriction.residue_inner
#print axioms KT3.HodgeRestriction.residue_pairing
#print axioms KT3.HodgeRestriction.residue_representatives
#print axioms KT3.HodgeRestriction.residue_of_stokes
