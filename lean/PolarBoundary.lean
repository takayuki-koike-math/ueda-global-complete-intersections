import PolarTrace
import TubeCoordinates

/-!
# Comparing the actual ANNS boundary current with the angular integral

The geometric input is a parametrization formula for the boundary current
on test forms. The test form used for the comparison is the actual wedge
with the limiting polar form. Only the local simple pole and its smooth
numerator are read in the specified frame.
-/
namespace KT3
open Filter Topology Set MeasureTheory TopologicalSpace Bundle Step2Flat
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Normal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p n : ℕ} {X : Type} [TopologicalSpace X] {d : ℕ} {P : Patch X d}
  {r t : ℝ} {x : X}

def reindex (e : p = n) (u : Form E p) : Form E n := e ▸ u

variable [FiniteDimensional ℝ E]

theorem swap_reindex (e : p+1 = n) (α dw : Form E 1) (γ : Form E p) (w c : ℂ) :
    c • left α (reindex e (w⁻¹ • left dw γ)) =
      -w⁻¹ • left dw (reindex e (c • left α γ)) := by
  subst n
  exact swap_log α dw γ w c

theorem Trace.read (T : Trace P E r x t) (e : n = 2*d) (h : p+1 = n)
    (α : Form E 1) (Ξ : Form E n) (γ : Form E p) (c : ℂ)
    (pole : Ξ = reindex h ((P.w x (r • dir t))⁻¹ • left T.dw γ))
    (num : reindex (h.trans e) (c • left α γ) = T.u) :
    c * left α Ξ (Matrix.vecCons (r • T.a) T.h ∘ finCongr (congrArg Nat.succ e)) =
      P.raw r x t := by
  subst n
  rw [pole, ← T.positive_raw]
  have he := swap_reindex h α T.dw γ (P.w x (r • dir t)) c
  rw [num] at he
  exact congrArg (fun u : Form E (2*d+1) => u (Matrix.vecCons (r • T.a) T.h)) he

end Normal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {d : ℕ}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {b : ℕ → H}
  {S : FixedTube H b} {P : Normal.Patch X d} {r : ℝ} {μ : Measure X}

/-- X may index a disjoint union of base patches. The partition and
volume coefficients are included in c. -/
structure BoundaryCharts (S : FixedTube H b) (P : Normal.Patch X d) (μ : Measure X) (r : ℝ) where
  e : S.F.n = 2*d
  j : X → ℝ → S.F.C.Index
  y : X → ℝ → S.F.E
  c : X → ℝ → ℂ
  T : ∀ x t, Normal.Trace P S.F.E r x t
  read : ∀ f : TubeTest S.F.C S.F.K (S.F.n+1),
    S.F.D.boundaryCurrent S.F.C S.F.K f =
    ∫ x, ∫ t in Icc (0:ℝ) (2*Real.pi), c x t *
      coordinate (S.F.C.chart (j x t)) (scalarForm S.F.C f.val) (y x t)
        (Matrix.vecCons (r • (T x t).a) (T x t).h ∘ finCongr (congrArg Nat.succ e)) ∂volume ∂μ

theorem BoundaryCharts.value (B : BoundaryCharts S P μ r) (v : H) {p : ℕ} (h : p+1 = S.F.n)
    (γ : X → ℝ → Form S.F.E p)
    (pole : ∀ x t, coordinate (S.F.C.chart (B.j x t)) (scalarForm S.F.C S.ξ.val) (B.y x t) =
      Normal.reindex h ((P.w x (r • Normal.dir t))⁻¹ • left (B.T x t).dw (γ x t)))
    (num : ∀ x t, Normal.reindex (h.trans B.e) (B.c x t •
      left (coordinate (S.F.C.chart (B.j x t)) (S.α v) (B.y x t)) (γ x t)) = (B.T x t).u) :
    S.value v = P.radialIntegral μ r := by
  rw [FixedTube.value,B.read,Normal.Patch.radialIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hw := coordinate_wedgeOne S.F.C S.F.K S.ξ (S.α v) (S.smooth v)
    (B.j x t) (B.y x t)
  exact (congrArg (fun f : Form S.F.E (S.F.n+1) =>
    B.c x t * f (Matrix.vecCons (r • (B.T x t).a) (B.T x t).h ∘
      finCongr (congrArg Nat.succ B.e))) hw).trans
        ((B.T x t).read B.e h _ _ (γ x t) _ (pole x t) (num x t))

end
end KT3
#print axioms KT3.Normal.swap_reindex
#print axioms KT3.Normal.Trace.read
#print axioms KT3.BoundaryCharts.value
