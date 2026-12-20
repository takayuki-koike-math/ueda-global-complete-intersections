import StokesLimit
import ANNS.ChapterI.EmbeddedBoundaryCurrents
import ANNS.ChapterI.ManifoldWedgeCurrents
import ANNS.ChapterI.ChartOpenForms

/-!
# Complex Stokes integrals on a tube and its boundary

The two exterior derivatives have different domains. The ambient primitive
is smooth across the center. The other primitive is only needed on the
boundary, which has no boundary of its own.
-/

namespace KT3
open Filter Topology MeasureTheory TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

structure TubeIntegrals where
  boundaryB : ℕ → ℂ
  boundaryDA : ℕ → ℂ
  bulkDB : ℕ → ℂ
  exact_zero : ∀ᶠ n in atTop, boundaryDA n = 0
  stokes : ∀ᶠ n in atTop, boundaryB n = bulkDB n

variable {H U W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

def TubeStokes.of_integrals (G : TubeIntegrals) {b : ℕ → H}
    (boundary : H →L[ℝ] U →L[ℝ] ℂ) (bulk : H →L[ℝ] W →L[ℝ] ℂ)
    {A : ℕ → U} {B : ℕ → W} {ξ : U}
    (limitA : Tendsto A atTop (𝓝 ξ)) (limitB : Tendsto B atTop (𝓝 0))
    (eqA : ∀ᶠ n in atTop, boundary (b n) (A n) = G.boundaryB n - G.boundaryDA n)
    (eqB : ∀ᶠ n in atTop, G.bulkDB n = -bulk (b n) (B n)) : TubeStokes U W b :=
  ⟨boundary, bulk, A, B, ξ, limitA, limitB, G.boundaryB, G.boundaryDA, G.bulkDB,
    eqA, G.exact_zero, G.stokes, eqB⟩

section Geometry
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {Ω : Set M}
  (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
  (K : CompactExhaustion M) (D : EmbeddedBoundary.Atlas E Ω (n+1) ι)

local instance formGroup (p : ℕ) :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance formComplex (p : ℕ) :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance formReal (p : ℕ) :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance formFiber (p : ℕ) :
    ∀ x, AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ => inferInstance

/-- A compactly supported extension of A from a collar of the boundary is
enough. Its exterior differential need not agree with the punctured-tube
formula near the center. -/
theorem boundary_exact_zero (a : (C.formCover (Fin n)).TestSpace K) :
    D.boundaryCurrent C K (testDCLM C K a) = 0 := by
  change D.boundaryValue C K (testDCLM C K a) = 0
  rw [← D.stokes C K, testD_square, map_zero]

/-- Both scalar Stokes identities are derived for one and the same oriented
atlas, using its actual complex-valued boundary and interior currents. -/
def TubeIntegrals.of_anns (a : ℕ → (C.formCover (Fin n)).TestSpace K)
    (s : ℕ → (C.formCover (Fin (n+1))).TestSpace K) : TubeIntegrals where
  boundaryB i := D.boundaryCurrent C K (s i)
  boundaryDA i := D.boundaryCurrent C K (testDCLM C K (a i))
  bulkDB i := D.current C K (testDCLM C K (s i))
  exact_zero := Eventually.of_forall fun i => boundary_exact_zero C K D (a i)
  stokes := Eventually.of_forall fun i => (D.stokes C K (s i)).symm

/-- The interior current only sees the values inside the closed tube.
The test form may have a nonzero exterior derivative outside it. -/
theorem bulk_vanishes (f : (C.formCover (Fin (n+1+1))).TestSpace K)
    (h : ∀ x ∈ Ω, scalarForm C f.val x = 0) :
    D.current C K f = 0 := by
  let L := (C.formCover (Fin (n+1+1))).sectionCarrier f
  have hf := (C.formCover (Fin (n+1+1))).sectionCarrier_supported f
  rw [D.current_apply C K f L (D.partition L) hf, D.total_apply]
  apply Finset.sum_eq_zero
  intro i _
  let P := D.patch ((D.partition L).chart i)
  unfold Patch.integral
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hx' : P.param x ∈ Ω := (P.maps hx).1
  unfold Patch.value ManifoldExteriorDerivative.pullback
  rw [weight_scalar]
  dsimp only
  rw [h _ hx']
  change P.sign • ((D.partition L).weight i (P.param x) • (0 : ℂ)) = 0
  rw [smul_zero, smul_zero]

/-- Integrate dA + α ∧ A = B. It suffices to impose the equation along
the boundary, so the extension of A in the interior is immaterial. -/
theorem boundary_equation (a : (C.formCover (Fin n)).TestSpace K)
    (s w : (C.formCover (Fin (n+1))).TestSpace K)
    (h : ∀ x ∈ D.boundary,
      scalarForm C (testDCLM C K a).val x + scalarForm C w.val x = scalarForm C s.val x) :
    D.boundaryCurrent C K w =
      D.boundaryCurrent C K s - D.boundaryCurrent C K (testDCLM C K a) := by
  have hz : D.boundaryCurrent C K (testDCLM C K a + w - s) = 0 := by
    apply D.boundaryCurrent_vanishes
    intro x hx
    change scalarFormLM C ((testDCLM C K a).val + w.val - s.val) x = 0
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, sub_eq_zero]
    exact h x hx
  rw [map_sub, map_add, sub_eq_zero, add_comm] at hz
  exact eq_sub_of_add_eq hz

/-- Integrate dB + α ∧ B = 0. Only the pointwise equation on the
closed tube is needed. This allows cutoff terms outside the tube. -/
theorem bulk_equation (s : (C.formCover (Fin (n+1))).TestSpace K)
    (w : (C.formCover (Fin (n+1+1))).TestSpace K)
    (h : ∀ x ∈ Ω,
      scalarForm C (testDCLM C K s).val x + scalarForm C w.val x = 0) :
    D.current C K (testDCLM C K s) = -D.current C K w := by
  have hz : D.current C K (testDCLM C K s + w) = 0 := by
    apply bulk_vanishes
    intro x hx
    change scalarFormLM C ((testDCLM C K s).val + w.val) x = 0
    rw [map_add, Pi.add_apply]
    exact h x hx
  rw [map_add] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Wedge by a one-form on the left. The transport changes only the
degree index from 1+p to p+1, keeping the order of the wedge factors. -/
def wedgeOne (α : Section (E := E) (M := M) 1)
    (hα : ∀ j, ContDiffOn ℝ ∞ (coordinate (C.chart j) α) (C.chart j).target)
    {p : ℕ} (u : (C.formCover (Fin p)).TestSpace K) :
    (C.formCover (Fin (p+1))).TestSpace K :=
  (congrArg (fun j : ℕ => (C.formCover (Fin j)).TestSpace K) (Nat.add_comm 1 p)).mp
    (testWedge C α hα K u)

/-- The connection term is a smooth one-form αᵢ on the tube, for instance
π*(conj bᵢ − bᵢ). The continuous bilinear maps model integration of its
wedge products in the normed spaces used for convergence. The two "read"
hypotheses identify the values of those maps with actual ANNS integrals.
All four integrated identities of Step 3 then follow from the two local
form equations and the Stokes theorem of ANNS I.8.22. -/
def TubeStokes.of_forms {b : ℕ → H}
    (boundary : H →L[ℝ] U →L[ℝ] ℂ) (bulk : H →L[ℝ] W →L[ℝ] ℂ)
    {A : ℕ → U} {B : ℕ → W} {ξ : U}
    (limitA : Tendsto A atTop (𝓝 ξ)) (limitB : Tendsto B atTop (𝓝 0))
    (a : ℕ → (C.formCover (Fin n)).TestSpace K)
    (s : ℕ → (C.formCover (Fin (n+1))).TestSpace K)
    (α : ℕ → Section (E := E) (M := M) 1)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (coordinate (C.chart j) (α i)) (C.chart j).target)
    (ha : ∀ᶠ i in atTop, ∀ x ∈ D.boundary, scalarForm C (testDCLM C K (a i)).val x +
      scalarForm C (wedgeOne C K (α i) (smooth i) (a i)).val x = scalarForm C (s i).val x)
    (hs : ∀ᶠ i in atTop, ∀ x ∈ Ω, scalarForm C (testDCLM C K (s i)).val x +
      scalarForm C (wedgeOne C K (α i) (smooth i) (s i)).val x = 0)
    (readA : ∀ᶠ i in atTop, boundary (b i) (A i) =
      D.boundaryCurrent C K (wedgeOne C K (α i) (smooth i) (a i)))
    (readB : ∀ᶠ i in atTop, bulk (b i) (B i) =
      D.current C K (wedgeOne C K (α i) (smooth i) (s i))) : TubeStokes U W b := by
  refine TubeStokes.of_integrals (TubeIntegrals.of_anns C K D a s) boundary bulk
    limitA limitB ?_ ?_
  · filter_upwards [ha, readA] with i h e
    exact e.trans (boundary_equation C K D (a i) (s i) _ h)
  · filter_upwards [hs, readB] with i h e
    exact (bulk_equation C K D (s i) _ h).trans (congrArg Neg.neg e.symm)

end Geometry
end
end KT3

#print axioms KT3.boundary_exact_zero
#print axioms KT3.TubeIntegrals.of_anns
#print axioms KT3.bulk_vanishes
#print axioms KT3.boundary_equation
#print axioms KT3.bulk_equation
#print axioms KT3.wedgeOne
#print axioms KT3.TubeStokes.of_forms
