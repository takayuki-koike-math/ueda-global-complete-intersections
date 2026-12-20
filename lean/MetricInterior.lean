import MetricTubes

/-! # Local angular changes and the interior Stokes test -/
open ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Topology ContDiff Manifold Classical
namespace KT3.LaurentFamily
open ANNS ANNS.ManifoldSimplexCurrents ANNS.EmbeddedBoundary ANNS.ChartOpenForms
open ANNS.ManifoldExteriorDerivative ANNS.ManifoldFormMaps ANNS.ScalarExteriorProduct Step2Flat
open MeasureTheory Set
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : H} {b : ℕ → H} {z : ℂ} {S : FixedTube H b} {P : PolarModel z} {t : ℝ}


structure InnerPanel (F : TubeAmbient) (P : PolarModel z) (Γ : P.X × ℝ → F.M) (t : ℝ) where
  [compact : CompactSpace F.M]
  [borel : BorelSpace P.X]
  A : ANNS.ChapterIII.ComplexGeometry.Atlas P.X
  a : A.Pure P.dim
  g : Fundamental.Metric a
  volume : P.μ = HodgeVolume.dV g
  e : F.n = 2*P.dim
  j : P.X → ℝ → F.C.Index
  T : ∀ x l, Normal.Trace P.P F.E t x l
  localData : SerreTube.Face.LocalAtlas g F.C Γ .inside t
    (fun p => j p.1 p.2)
    (fun p => Matrix.vecCons (t • (T p.1 p.2).a) (T p.1 p.2).h ∘
      finCongr (congrArg Nat.succ e)) F.D

def InnerPanel.face {F : TubeAmbient} {Γ : P.X × ℝ → F.M} (R : InnerPanel F P Γ t)
    (S : FixedTube H b) (h : S.F = F) : PositiveFace S P t := by
  subst F
  letI := R.compact
  letI := R.borel
  exact PositiveFace.ofLocal S P R.g R.volume Γ R.e R.j R.T R.localData

def InnerMatch (S : FixedTube H b) (v : H) (R : PositiveFace S P t) : Prop :=
  ∃ (p : ℕ) (h : p+1 = S.F.n) (γ : P.X → ℝ → KT3.Step2Flat.Form S.F.E p),
    (∀ x l, coordinate (S.F.C.chart (R.j x l)) (scalarForm S.F.C S.ξ.val) (R.y x l) =
      Normal.reindex h ((P.P.w x (t • Normal.dir l))⁻¹ • left (R.T x l).dw (γ x l))) ∧
    (∀ x l, Normal.reindex (h.trans R.e)
      (left (coordinate (S.F.C.chart (R.j x l)) (S.α v) (R.y x l)) (γ x l)) = (R.T x l).u)

theorem InnerPanel.reads {F : TubeAmbient} {Γ : P.X × ℝ → F.M} (R : InnerPanel F P Γ t)
    (h : S.F = F) (hm : InnerMatch S v (R.face S h)) : ReadsCircle S v P t :=
  ⟨R.face S h,hm⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.InnerPanel.face
#print axioms KT3.LaurentFamily.InnerPanel.reads
