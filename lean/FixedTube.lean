import StokesGeometry

/-!
# The two currents at a fixed tube radius

The test forms carry their usual ANNS topology. Only the real vector space
of one-form parameters needs to be finite dimensional. Convergence against
each fixed parameter will suffice for convergence in the operator norm.
-/

namespace KT3
open Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Reconstruct a functional from its values on one finite basis. -/
theorem functional_limit [FiniteDimensional ℝ H] {f : ℕ → H →L[ℝ] ℂ} {g : H →L[ℝ] ℂ}
    (h : ∀ v, Tendsto (fun i => f i v) atTop (𝓝 (g v))) :
    Tendsto f atTop (𝓝 g) := by
  let e := Module.finBasis ℝ H
  let P : (H →L[ℝ] ℂ) →ₗ[ℝ] (Fin (Module.finrank ℝ H) → ℂ) :=
    { toFun := fun L j => L (e j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective P := by
    intro L M he
    have hL : L.toLinearMap = M.toLinearMap := e.ext fun i => congrFun he i
    exact ContinuousLinearMap.ext (fun x => LinearMap.congr_fun hL x)
  obtain ⟨Q,hQ⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hid (x : H →L[ℝ] ℂ) : Q (P x) = x := LinearMap.congr_fun hQ x
  have hp : Tendsto (fun i => P (f i)) atTop (𝓝 (P g)) :=
    tendsto_pi_nhds.mpr (fun j => h (e j))
  simpa only [Function.comp_def, hid] using
    (Q.continuous_of_finiteDimensional.tendsto (P g)).comp hp

section Wedge

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
  (K : CompactExhaustion M)

local instance testGroup (p : ℕ) :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance testComplex (p : ℕ) :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance testReal (p : ℕ) :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance testFiber (p : ℕ) :
    ∀ x, AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ => inferInstance
local instance tangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance tangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance tangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

abbrev TubeTest (p : ℕ) := (C.formCover (Fin p)).TestSpace K

private def transportTest {p q : ℕ} (e : p = q) :
    TubeTest C K p →ₗ[ℂ] TubeTest C K q := by
  subst q
  exact LinearMap.id

private theorem transportTest_apply {p q : ℕ} (e : p = q) (u : TubeTest C K p) :
    transportTest C K e u = (congrArg (TubeTest C K) e).mp u := by
  subst q
  rfl

variable (α : H →ₗ[ℝ] Section (E := E) (M := M) 1)
  (hs : ∀ v j, ContDiffOn ℝ ∞ (coordinate (C.chart j) (α v)) (C.chart j).target)
  {p : ℕ} (u : TubeTest C K p)

private theorem wedge_add (v w : H) :
    testWedge C (α (v+w)) (hs _ ) K u =
      testWedge C (α v) (hs _) K u + testWedge C (α w) (hs _) K u := by
  apply Subtype.ext
  apply scalarForm_injective C
  change _ = scalarFormLM C ((testWedge C (α v) (hs _) K u).val +
    (testWedge C (α w) (hs _) K u).val)
  rw [testWedge_scalarForm, map_add (scalarFormLM C)]
  change _ = scalarForm C (testWedge C (α v) (hs _) K u).val +
    scalarForm C (testWedge C (α w) (hs _) K u).val
  rw [testWedge_scalarForm, testWedge_scalarForm, map_add]
  funext x
  exact congrArg (fun L => L (scalarForm C u.val x))
    (map_add (ScalarExteriorProduct.wedgeCLM (q := p)) (α v x) (α w x))

private theorem wedge_scale (r : ℝ) (v : H) :
    testWedge C (α (r • v)) (hs _) K u = (r : ℂ) • testWedge C (α v) (hs _) K u := by
  apply Subtype.ext
  apply scalarForm_injective C
  change _ = scalarFormLM C ((r : ℂ) • (testWedge C (α v) (hs _) K u).val)
  rw [testWedge_scalarForm, map_smul (scalarFormLM C)]
  change _ = (r : ℂ) • scalarForm C (testWedge C (α v) (hs _) K u).val
  rw [testWedge_scalarForm, map_smul]
  funext x
  have h : r • (α v x) = (r : ℂ) • (α v x) := by
    ext w
    exact Complex.real_smul
  unfold sectionWedge
  rw [Pi.smul_apply, h]
  exact congrArg (fun L => L (scalarForm C u.val x))
    (map_smul (ScalarExteriorProduct.wedgeCLM (q := p)) (r : ℂ) (α v x))

/-- Evaluate a complex current on the left wedge with the real-linear
one-form parameter. The test space need not have a norm. -/
def tubeFunctional [FiniteDimensional ℝ H]
    (T : StrongDual ℂ (TubeTest C K (p+1))) : H →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => T (transportTest C K (Nat.add_comm 1 p)
        (testWedge C (α v) (hs v) K u))
      map_add' := by
        intro v w
        rw [wedge_add C K α hs u v w, map_add, map_add]
      map_smul' := by
        intro r v
        rw [wedge_scale C K α hs u r v, map_smul, map_smul]
        exact Complex.real_smul.symm }

theorem tubeFunctional_apply [FiniteDimensional ℝ H]
    (T : StrongDual ℂ (TubeTest C K (p+1))) (v : H) :
    tubeFunctional C K α hs u T v = T (wedgeOne C K (α v) (hs v) u) :=
  congrArg T (transportTest_apply C K (Nat.add_comm 1 p) (testWedge C (α v) (hs v) K u))

end Wedge

/-- Charts for the ambient manifold and an oriented atlas for the closed tube. -/
structure TubeAmbient where
  E : Type
  M : Type
  [group : NormedAddCommGroup E]
  [vector : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [topology : TopologicalSpace M]
  [charts : ChartedSpace E M]
  [manifold : IsManifold 𝓘(ℝ,E) ∞ M]
  [hausdorff : T2Space M]
  [sigma : SigmaCompactSpace M]
  ι : Type
  n : ℕ
  Ω : Set M
  C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  K : CompactExhaustion M
  D : EmbeddedBoundary.Atlas E Ω (n+1) ι

attribute [instance] TubeAmbient.group TubeAmbient.vector TubeAmbient.finite
  TubeAmbient.topology TubeAmbient.charts TubeAmbient.manifold TubeAmbient.hausdorff TubeAmbient.sigma

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

/-- The one-form parameter is real-linear since it may involve conjugation.
The test extensions of a and ξ are used only along the boundary.
The extension of s is used throughout the closed tube. -/
structure FixedTube (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (b : ℕ → H) where
  F : TubeAmbient
  a : ℕ → TubeTest F.C F.K F.n
  s : ℕ → TubeTest F.C F.K (F.n+1)
  ξ : TubeTest F.C F.K F.n
  α : H →ₗ[ℝ] Section (E := F.E) (M := F.M) 1
  smooth : ∀ v j, ContDiffOn ℝ ∞ (coordinate (F.C.chart j) (α v)) (F.C.chart j).target
  ha : ∀ᶠ i in atTop, ∀ x ∈ F.D.boundary, scalarForm F.C (testDCLM F.C F.K (a i)).val x +
      scalarForm F.C (wedgeOne F.C F.K (α (b i)) (smooth (b i)) (a i)).val x =
        scalarForm F.C (s i).val x
  hs : ∀ᶠ i in atTop, ∀ x ∈ F.Ω, scalarForm F.C (testDCLM F.C F.K (s i)).val x +
      scalarForm F.C (wedgeOne F.C F.K (α (b i)) (smooth (b i)) (s i)).val x = 0

namespace FixedTube

variable {b : ℕ → H} (S : FixedTube H b)

def boundary (i : ℕ) (v : H) : ℂ :=
  S.F.D.boundaryCurrent S.F.C S.F.K
    (wedgeOne S.F.C S.F.K (S.α v) (S.smooth v) (S.a i))

def bulk (i : ℕ) (v : H) : ℂ :=
  S.F.D.current S.F.C S.F.K
    (wedgeOne S.F.C S.F.K (S.α v) (S.smooth v) (S.s i))

def value (v : H) : ℂ :=
  S.F.D.boundaryCurrent S.F.C S.F.K (wedgeOne S.F.C S.F.K (S.α v) (S.smooth v) S.ξ)

/-- Pointwise convergence in the one-form parameter, at this fixed radius. -/
def Converges : Prop :=
  (∀ v, Tendsto (fun i => S.boundary i v) atTop (𝓝 (S.value v))) ∧
  (∀ v, Tendsto (fun i => S.bulk i v) atTop (𝓝 0))

variable [FiniteDimensional ℝ H]

private def bd (i : ℕ) : H →L[ℝ] ℂ :=
  tubeFunctional S.F.C S.F.K S.α S.smooth (S.a i) (S.F.D.boundaryCurrent S.F.C S.F.K)

private def vol (i : ℕ) : H →L[ℝ] ℂ :=
  tubeFunctional S.F.C S.F.K S.α S.smooth (S.s i) (S.F.D.current S.F.C S.F.K)

private def last : H →L[ℝ] ℂ :=
  tubeFunctional S.F.C S.F.K S.α S.smooth S.ξ (S.F.D.boundaryCurrent S.F.C S.F.K)

private theorem bd_eq (i : ℕ) (v : H) : S.bd i v = S.boundary i v :=
  tubeFunctional_apply S.F.C S.F.K S.α S.smooth (S.a i) _ v

private theorem vol_eq (i : ℕ) (v : H) : S.vol i v = S.bulk i v :=
  tubeFunctional_apply S.F.C S.F.K S.α S.smooth (S.s i) _ v

private theorem last_eq (v : H) : S.last v = S.value v :=
  tubeFunctional_apply S.F.C S.F.K S.α S.smooth S.ξ _ v

/-- Construct the continuous bilinear pairings from the actual test forms
and the currents, using only the two pointwise limits of integrals. -/
def toTubeStokes (h : S.Converges) : TubeStokes (H →L[ℝ] ℂ) (H →L[ℝ] ℂ) b := by
  have hA : Tendsto S.bd atTop (𝓝 S.last) := by
    apply functional_limit
    intro v
    simp only [bd_eq, last_eq]
    exact h.1 v
  have hB : Tendsto S.vol atTop (𝓝 0) := by
    apply functional_limit
    intro v
    simp only [vol_eq, zero_apply]
    exact h.2 v
  exact TubeStokes.of_forms S.F.C S.F.K S.F.D (b := b)
    (ContinuousLinearMap.apply ℝ ℂ) (ContinuousLinearMap.apply ℝ ℂ) hA hB S.a S.s
    (fun i => S.α (b i)) (fun i => S.smooth (b i)) S.ha S.hs
    (Eventually.of_forall fun i => S.bd_eq i (b i))
    (Eventually.of_forall fun i => S.vol_eq i (b i))

theorem eval_eq (h : S.Converges) (v : H) :
    (S.toTubeStokes h).boundary v (S.toTubeStokes h).ξ = S.value v :=
  S.last_eq v

end FixedTube

end
end KT3

#print axioms KT3.functional_limit
#print axioms KT3.tubeFunctional
#print axioms KT3.FixedTube.toTubeStokes
#print axioms KT3.FixedTube.eval_eq
