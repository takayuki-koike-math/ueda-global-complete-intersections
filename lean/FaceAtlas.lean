import FaceMeasure

/-! # Integration over a tube face from chartwise change of variables -/

namespace KT3.SerreTube
open Filter Topology MeasureTheory TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open BoxFormStokes
open scoped ContDiff Manifold ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Face
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    [T2Space X] [CompactSpace X] {ι : Type} (B : EmbeddedBoundary.Atlas E Ω n ι)
    (K : CompactExhaustion X) {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (j : Z → C.Index) (y : Z → E) (v : Z → Fin n → E)

/-- The weights come from the actual smooth partition on the ambient space. -/
structure Cover where
  split : B.Splitting univ
  localChange : ∀ i : split.Index,
    Transport C (B.patch (split.chart i)) μ j y v (split.weight i)

variable {C B μ j y v} (A : Cover C B μ j y v)

include A in
theorem Cover.integral (f : TubeTest C K n) :
    Integrable (eval C j y v f.val) μ ∧
      B.boundaryCurrent C K f = ∫ p, eval C j y v f.val p ∂μ := by
  let g : A.split.Index → Z → ℂ := fun i p =>
    A.split.weight i ((C.chart (j p)).symm (y p)) • eval C j y v f.val p
  have h (i : A.split.Index) := (A.localChange i).change f.val B.closed (A.split.subordinate i)
  have hh : ∀ i ∈ (Finset.univ : Finset A.split.Index), Integrable (g i) μ :=
    fun i _ => (h i).1
  have he : eval C j y v f.val = fun p => ∑ i, g i p := by
    funext p
    simp only [g, ← Finset.sum_smul, A.split.sum_eq_one _ (mem_univ _), one_smul]
  have hs : f.val ∈ (C.formCover (Fin n)).supported univ :=
    fun x hx => (hx (mem_univ x)).elim
  rw [he,B.boundaryCurrent_apply C K f ⟨univ,isCompact_univ⟩ A.split hs]
  exact ⟨integrable_finsetSum _ hh,
    (Finset.sum_congr rfl fun i _ => (h i).2).trans (integral_finsetSum _ hh).symm⟩

end Face
open ANNS.ChapterIII.ComplexGeometry HolBundle

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {AX : ANNS.ChapterIII.ComplexGeometry.Atlas X} {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y}
    {d : ℕ} {bx : AX.Pure (d+1)} {b : A.Pure d}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric b)
    (Ω : Set X) (P : Normal.Patch Y d) (t : ℝ)
/-- The product parameter uses the actual Hermitian measure of Y. Only
the normal angular frame is reversed, as prescribed by the exterior orientation. -/
def FaceData (F : Exterior Ω (2*d)) (j : Y → ℝ → F.C.Index)
    (y : Y → ℝ → F.E) (T : ∀ x l, Normal.Trace P F.E t x l) :=
  let _ := borel Y
  Face.Cover F.C F.D
    ((Serre.Excision.volume gy).prod (MeasureTheory.volume.restrict (Icc (0:ℝ) (2*Real.pi))))
    (fun p => j p.1 p.2) (fun p => y p.1 p.2)
    (fun p => Matrix.vecCons (-(t • (T p.1 p.2).a)) (T p.1 p.2).h)

variable {gx gy Ω P t} {F : Exterior Ω (2*d)} {j : Y → ℝ → F.C.Index}
    {y : Y → ℝ → F.E} {T : ∀ x l, Normal.Trace P F.E t x l}
    (R : FaceData gy Ω P t F j y T)

include R in
omit [T2Space Y] in
theorem FaceData.oriented (f : TubeTest F.C F.K (2*d+1)) :
    let _ := borel Y
    F.D.boundaryCurrent F.C F.K f =
      ∫ x, ∫ l in Icc (0:ℝ) (2*Real.pi),
        coordinate (F.C.chart (j x l)) (scalarForm F.C f.val) (y x l)
          (Matrix.vecCons (-(t • (T x l).a)) (T x l).h)
        ∂MeasureTheory.volume ∂Serre.Excision.volume gy := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  have h := Face.Cover.integral F.K R f
  let _ : IsFiniteMeasure (Serre.Excision.volume gy) :=
    (inferInstance : IsFiniteMeasure (HodgeVolume.dV gy))
  exact h.2.trans (integral_prod _ h.1)

def FaceData.charts (gx : Fundamental.Metric bx)
    (a : X → F.C.Index) (z : X → F.E)
    (jac : X → (F.E [⋀^Fin (2*d+1+1)]→L[ℝ] ℂ) → ℂ)
    (read : ∀ f : TubeTest F.C F.K (2*d+1+1),
      let _ := borel X
      F.D.current F.C F.K f =
        ∫ x in Ω, jac x (coordinate (F.C.chart (a x)) (scalarForm F.C f.val) (z x))
          ∂Serre.Excision.volume gx) :
    Charts gx gy Ω P t :=
  ⟨F,F.D.closed,a,z,jac,read,j,y,T,R.oriented⟩

end
end KT3.SerreTube

#print axioms KT3.SerreTube.Face.Cover.integral
#print axioms KT3.SerreTube.FaceData.oriented
#print axioms KT3.SerreTube.FaceData.charts
