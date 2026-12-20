import FixedTube
import SerreExcision
import ResidueIntegral

/-! # Applying Stokes on the outside of a shrinking tube

Use the orientation of the exterior domain. The normal circle is then
clockwise. The top form in the interior may be nonzero. -/
namespace KT3.SerreTube
open MeasureTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096



variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

structure Exterior (Ω : Set X) (k : ℕ) where
  E : Type
  [group : NormedAddCommGroup E]
  [vector : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [charts : ChartedSpace E X]
  [manifold : IsManifold 𝓘(ℝ,E) ∞ X]
  ι : Type
  C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ))
  K : CompactExhaustion X
  D : EmbeddedBoundary.Atlas E Ω (k+1) ι

attribute [instance] Exterior.group Exterior.vector Exterior.finite
  Exterior.charts Exterior.manifold

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


variable {Ω : Set X} {k : ℕ}

/-- s is an extension of the polar primitive off the open tube.
The top-degree density is read separately from the primitive. -/
structure Comparison (Ω : Set X) (k : ℕ) (inside circle : ℂ) where
  F : Exterior Ω k
  s : TubeTest F.C F.K (k+1)
  w : TubeTest F.C F.K (k+1+1)
  differential : ∀ x ∈ Ω, scalarForm F.C (testDCLM F.C F.K s).val x =
    scalarForm F.C w.val x
  interior : F.D.current F.C F.K w = inside
  boundary : F.D.boundaryCurrent F.C F.K s = circle

theorem stokes {a c : ℂ} (P : Comparison Ω k a c) : a = c := by
  obtain ⟨F,s,w,hw,rfl,rfl⟩ := P
  have h : F.D.current F.C F.K (testDCLM F.C F.K s - w) = 0 := by
    apply bulk_vanishes
    intro x hx
    change scalarFormLM F.C ((testDCLM F.C F.K s).val - w.val) x = 0
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact hw x hx
  rw [map_sub, sub_eq_zero] at h
  exact h.symm.trans (F.D.stokes F.C F.K s)

open ANNS.ChapterIII.ComplexGeometry HolBundle Serre.Excision
variable {A : ANNS.ChapterIII.ComplexGeometry.Atlas X} {r p q n : ℕ} {b : A.Pure n}
    {E : Object A r} (g : Fundamental.Metric b)
    (u : E.data.Form ⊤ 0 p) (w : (Presentation.Dual.bundle E.data).data.Form ⊤ n q)

def outside (ρ : X → ℝ) (t : ℝ) := {x | t ≤ ρ x}

def Positive (ρ : X → ℝ) : Prop :=
  let _ := borel X
  ∀ᵐ x ∂Serre.Excision.volume g, 0 < ρ x

omit [T2Space X] in
theorem exhausts {ρ : X → ℝ} (h : Positive g ρ) : Exhausts g (outside ρ) := by
  let _ := borel X
  filter_upwards [show ∀ᵐ x ∂Serre.Excision.volume g, 0 < ρ x from h] with x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with t ht
  exact le_of_lt (show t < ρ x from ht)

def factor : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)

theorem factor_ne : factor ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
  (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [FirstCountableTopology Y] {B : ANNS.ChapterIII.ComplexGeometry.Atlas Y}
    {d s a j : ℕ} {e : B.Pure d} {L : Object B s} (G : Fundamental.Metric e)
    (v : L.data.Form ⊤ 0 a) (θ : (Presentation.Dual.bundle L.data).data.Form ⊤ d j)

def radial (P : Normal.Patch Y d) (t : ℝ) :=
  let _ := borel Y
  P.radialIntegral (Serre.Excision.volume G) t

/-- The value on Y is read pointwise in the ANNS order. Neither the
limit nor an equality between the two Serre integrals is an input. -/
theorem residue (P : Normal.Patch Y d)
    (hP : P.theta = density (E := L) G v θ) :
    Tendsto (radial G P) (𝓝[>] (0:ℝ))
      (𝓝 (factor * Serre.integral (E := L) G v θ)) := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  have h := P.residue_limit (HodgeVolume.dV G)
  rw [hP] at h
  exact h

theorem integral (ρ : X → ℝ) (hρ : Continuous ρ) (hp : Positive g ρ)
    (P : Normal.Patch Y d) (hP : P.theta = density (E := L) G v θ)
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (Comparison (outside ρ t) (2*d)
      (away (E := E) g u w (outside ρ t)) (radial G P t))) :
    Serre.integral (E := E) g u w = factor * Serre.integral (E := L) G v θ := by
  have h := Serre.Excision.limit (E := E) g u w
    (S := outside ρ) (fun _ => isClosed_le continuous_const hρ) (exhausts g hp)
  exact tendsto_nhds_unique
    (h.congr' (hc.mono fun _ ht => stokes ht.some)) (residue G v θ P hP)

end
end KT3.SerreTube
#print axioms KT3.SerreTube.stokes
#print axioms KT3.SerreTube.exhausts
#print axioms KT3.SerreTube.factor_ne
#print axioms KT3.SerreTube.residue
#print axioms KT3.SerreTube.integral
