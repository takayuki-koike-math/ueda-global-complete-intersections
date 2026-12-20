import BoundaryReading
import FaceAtlas

/-! # Positively oriented boundary parametrization for the Stokes step -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 810000
set_option synthInstance.maxHeartbeats 220000




namespace KT3.LaurentFamily
open ANNS ANNS.ManifoldSimplexCurrents ANNS.EmbeddedBoundary ANNS.ChartOpenForms
open ANNS.ManifoldExteriorDerivative ANNS.ManifoldFormMaps ANNS.ScalarExteriorProduct Step2Flat
open MeasureTheory Set
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : H} {b : ℕ → H} {z : ℂ} {S : FixedTube H b} {P : PolarModel z} {t : ℝ}

structure PositiveFace (S : FixedTube H b) (P : PolarModel z) (t : ℝ) where
  compact : CompactSpace S.F.M
  e : S.F.n = 2*P.dim
  j : P.X → ℝ → S.F.C.Index
  y : P.X → ℝ → S.F.E
  T : ∀ x l, Normal.Trace P.P S.F.E t x l
  change : SerreTube.Face.Cover S.F.C S.F.D
    (P.μ.prod (MeasureTheory.volume.restrict (Icc (0:ℝ) (2*Real.pi))))
    (fun p => j p.1 p.2) (fun p => y p.1 p.2)
    (fun p => Matrix.vecCons (t • (T p.1 p.2).a) (T p.1 p.2).h ∘ finCongr (congrArg Nat.succ e))

def PositiveFace.charts (R : PositiveFace S P t) : BoundaryCharts S P.P P.μ t where
  e := R.e
  j := R.j
  y := R.y
  c := fun _ _ => 1
  T := R.T
  read := by
    intro f
    let _ := R.compact
    have h := R.change.integral S.F.K f
    simp only [one_mul]
    exact h.2.trans (integral_prod _ h.1)

def ReadsCircle (S : FixedTube H b) (v : H) (P : PolarModel z) (t : ℝ) : Prop :=
  ∃ (R : PositiveFace S P t) (p : ℕ) (h : p+1 = S.F.n)
      (γ : P.X → ℝ → KT3.Step2Flat.Form S.F.E p),
    (∀ x l, coordinate (S.F.C.chart (R.j x l)) (scalarForm S.F.C S.ξ.val) (R.y x l) =
      Normal.reindex h ((P.P.w x (t • Normal.dir l))⁻¹ • left (R.T x l).dw (γ x l))) ∧
    (∀ x l, Normal.reindex (h.trans R.e)
      (left (coordinate (S.F.C.chart (R.j x l)) (S.α v) (R.y x l)) (γ x l)) = (R.T x l).u)

theorem ReadsCircle.onCircle (h : ReadsCircle S v P t) : OnCircle S v P t := by
  obtain ⟨R,p,e,γ,h₁,h₂⟩ := h
  refine ⟨R.charts,p,e,γ,h₁,?_⟩
  intro x l
  rw [show R.charts.c x l = 1 from rfl,one_smul]
  exact h₂ x l

theorem ReadsCircle.integral (h : ReadsCircle S v P t) :
    S.value v = P.P.radialIntegral P.μ t := h.onCircle.integral

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.PositiveFace.charts
#print axioms KT3.LaurentFamily.ReadsCircle.integral
