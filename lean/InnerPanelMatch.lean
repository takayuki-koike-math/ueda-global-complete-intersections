import MetricInterior

/-! # Reading the limiting test and the one-form in a chosen realization of the tube -/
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



variable {F : TubeAmbient} {Γ : P.X × ℝ → F.M} (J : InnerPanel F P Γ t)
    (S : FixedTube H b) (h : S.F = F)

def _root_.KT3.FixedTube.readXi : TubeTest F.C F.K F.n := h ▸ S.ξ

def _root_.KT3.FixedTube.readAlpha (v : H) : Section (E := F.E) (M := F.M) 1 := h ▸ S.α v

def _root_.KT3.FixedTube.withXi (ξ : TubeTest F.C F.K F.n) : FixedTube H b :=
  { S with ξ := h.symm ▸ ξ }

theorem _root_.KT3.FixedTube.readXi_withXi (ξ : TubeTest F.C F.K F.n) :
    (S.withXi h ξ).readXi (F := F) h = ξ := by
  subst F
  rfl

theorem _root_.KT3.FixedTube.readAlpha_withXi (ξ : TubeTest F.C F.K F.n) :
    (S.withXi h ξ).readAlpha (F := F) h v = S.readAlpha h v := by
  subst F
  rfl

theorem InnerPanel.match_of_chart (p : ℕ) (d : p+1 = F.n)
    (γ : P.X → ℝ → KT3.Step2Flat.Form F.E p)
    (hs : ∀ x l, coordinate (F.C.chart (J.j x l)) (scalarForm F.C (S.readXi h).val)
        (F.C.chart (J.j x l) (Γ (x,l))) =
      Normal.reindex d ((P.P.w x (t • Normal.dir l))⁻¹ • left (J.T x l).dw (γ x l)))
    (hu : ∀ x l, Normal.reindex (d.trans J.e)
      (left (coordinate (F.C.chart (J.j x l)) (S.readAlpha h v)
        (F.C.chart (J.j x l) (Γ (x,l)))) (γ x l)) = (J.T x l).u) :
    InnerMatch S v (J.face S h) := by
  subst F
  exact ⟨p,d,γ,hs,hu⟩

end
end KT3.LaurentFamily
#print axioms KT3.FixedTube.readXi_withXi
#print axioms KT3.FixedTube.readAlpha_withXi
#print axioms KT3.LaurentFamily.InnerPanel.match_of_chart
