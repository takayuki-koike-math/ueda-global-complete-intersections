import BulkMeasure

/-! # Integration over a tube exterior from chartwise change of variables -/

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

namespace Bulk
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    [T2Space X] [CompactSpace X] {ι : Type} (B : EmbeddedBoundary.Atlas E Ω n ι)
    (K : CompactExhaustion X) [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    (j : X → C.Index) (y : X → E) (v : X → Fin (n+1) → E)

/-- A full-dimensional transport on each patch of a finite splitting. -/
structure Cover where
  split : B.Splitting univ
  localChange : ∀ i : split.Index,
    Transport C (B.patch (split.chart i)) μ j y v

variable {C B μ j y v} (A : Cover C B μ j y v)

include A in
theorem Cover.integral (f : TubeTest C K (n+1)) :
    IntegrableOn (Face.eval C j y v f.val) Ω μ ∧
      B.current C K f = ∫ x in Ω, Face.eval C j y v f.val x ∂μ := by
  let g : A.split.Index → X → ℂ := fun i x =>
    A.split.weight i x • Face.eval C j y v f.val x
  have h (i : A.split.Index) :=
    (A.localChange i).change (A.split.weight i) f.val B.closed (A.split.subordinate i)
  have hh : ∀ i ∈ (Finset.univ : Finset A.split.Index), Integrable (g i) (μ.restrict Ω) :=
    fun i _ => (h i).1
  have he : Face.eval C j y v f.val = fun x => ∑ i, g i x := by
    funext x
    simp only [g, ← Finset.sum_smul, A.split.sum_eq_one _ (mem_univ _), one_smul]
  have hs : f.val ∈ (C.formCover (Fin (n+1))).supported univ :=
    fun x hx => (hx (mem_univ x)).elim
  rw [he,B.current_apply C K f ⟨univ,isCompact_univ⟩ A.split hs,B.total_apply]
  exact ⟨integrable_finsetSum _ hh,
    (Finset.sum_congr rfl fun i _ => (h i).2).trans (integral_finsetSum _ hh).symm⟩

end Bulk
open ANNS.ChapterIII.ComplexGeometry HolBundle

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {AX : ANNS.ChapterIII.ComplexGeometry.Atlas X} {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y}
    {d : ℕ} {bx : AX.Pure (d+1)} {b : A.Pure d}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric b)
    (Ω : Set X) (P : Normal.Patch Y d) (t : ℝ)

def BulkData (F : Exterior Ω (2*d)) (a : X → F.C.Index) (z : X → F.E)
    (v : X → Fin (2*d+1+1) → F.E) :=
  let _ := borel X
  Bulk.Cover F.C F.D (Serre.Excision.volume gx) a z v

theorem BulkData.read {gx : Fundamental.Metric bx} {Ω : Set X} {F : Exterior Ω (2*d)}
    {a : X → F.C.Index} {z : X → F.E} {v : X → Fin (2*d+1+1) → F.E}
    (R : BulkData gx Ω F a z v) (f : TubeTest F.C F.K (2*d+1+1)) :
    let _ := borel X
    F.D.current F.C F.K f =
      ∫ x in Ω, coordinate (F.C.chart (a x)) (scalarForm F.C f.val) (z x) (v x)
        ∂Serre.Excision.volume gx := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  exact (Bulk.Cover.integral F.K R f).2

/-- The two measures are compared locally on each chart of the chosen atlas.
All current identities follow from the determinants and scalar measures. -/
structure Measured where
  F : Exterior Ω (2*d)
  a : X → F.C.Index
  z : X → F.E
  v : X → Fin (2*d+1+1) → F.E
  bulk : BulkData gx Ω F a z v
  j : Y → ℝ → F.C.Index
  y : Y → ℝ → F.E
  T : ∀ x l, Normal.Trace P F.E t x l
  face : FaceData gy Ω P t F j y T

variable {gx gy Ω P t}

def Measured.charts (M : Measured gx gy Ω P t) : Charts gx gy Ω P t :=
  M.face.charts gx M.a M.z (fun x α => α (M.v x)) M.bulk.read

end
end KT3.SerreTube

#print axioms KT3.SerreTube.Bulk.Cover.integral
#print axioms KT3.SerreTube.BulkData.read
#print axioms KT3.SerreTube.Measured.charts
