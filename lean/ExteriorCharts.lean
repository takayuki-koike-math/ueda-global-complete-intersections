import SerreTube
import PolarTrace

/-! # Reading the two currents of an exterior domain in coordinates -/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat
open Filter Topology MeasureTheory TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6800

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {AX : ANNS.ChapterIII.ComplexGeometry.Atlas X} {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y}
    {d : ℕ} {bx : AX.Pure (d+1)} {b : A.Pure d}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric b)
    (Ω : Set X) (P : Normal.Patch Y d) (t : ℝ)
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

/-- The two change-of-variables formulas apply to every test form of
the relevant degree. The reversed angular vector is the exterior orientation. -/
structure Charts where
  F : Exterior Ω (2*d)
  closed : IsClosed Ω
  a : X → F.C.Index
  z : X → F.E
  jac : X → (F.E [⋀^Fin (2*d+1+1)]→L[ℝ] ℂ) → ℂ
  read : ∀ f : TubeTest F.C F.K (2*d+1+1),
    let _ := borel X
    F.D.current F.C F.K f =
      ∫ x in Ω, jac x (coordinate (F.C.chart (a x)) (scalarForm F.C f.val) (z x))
        ∂Serre.Excision.volume gx
  j : Y → ℝ → F.C.Index
  y : Y → ℝ → F.E
  T : ∀ x s, Normal.Trace P F.E t x s
  oriented : ∀ f : TubeTest F.C F.K (2*d+1),
    let _ := borel Y
    F.D.boundaryCurrent F.C F.K f =
      ∫ x, ∫ s in Set.Icc (0:ℝ) (2*Real.pi),
        coordinate (F.C.chart (j x s)) (scalarForm F.C f.val) (y x s)
          (Matrix.vecCons (-(t • (T x s).a)) (T x s).h)
        ∂MeasureTheory.volume ∂Serre.Excision.volume gy

variable {gx gy Ω P t} (C : Charts gx gy Ω P t)

/-- Only two pointwise formulas are required for the chosen extension.
The differential is tested on the exterior, not on the deleted tube. -/
def Charts.comparison {r a j : ℕ} {V : Object AX r}
    (u : V.data.Form ⊤ 0 a) (w : (Presentation.Dual.bundle V.data).data.Form ⊤ (d+1) j)
    (s : TubeTest C.F.C C.F.K (2*d+1))
    (top : ∀ x ∈ Ω, C.jac x
      (coordinate (C.F.C.chart (C.a x)) (scalarForm C.F.C (testDCLM C.F.C C.F.K s).val)
        (C.z x)) = Serre.Excision.density (E := V) gx u w x)
    (pole : ∀ x l, coordinate (C.F.C.chart (C.j x l)) (scalarForm C.F.C s.val) (C.y x l) =
      (P.w x (t • Normal.dir l))⁻¹ • left (C.T x l).dw (C.T x l).u) :
    Comparison Ω (2*d) (Serre.Excision.away (E := V) gx u w Ω) (radial gy P t) where
  F := C.F
  s := s
  w := testDCLM C.F.C C.F.K s
  differential := fun _ _ => rfl
  interior := by
    let _ := borel X
    let _ : BorelSpace X := ⟨rfl⟩
    rw [C.read]
    exact setIntegral_congr_fun C.closed.measurableSet top
  boundary := by
    let _ := borel Y
    rw [C.oriented]
    simp_rw [pole]
    exact Normal.Trace.exterior_integral (Serre.Excision.volume gy) C.T

end
end KT3.SerreTube
#print axioms KT3.SerreTube.Charts.comparison
