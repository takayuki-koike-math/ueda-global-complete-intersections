module

public import LevelOrientation
public import ANNS.ChapterIII.RealAlternatingBasis
public import ANNS.ChapterIII.UnderlyingSmooth

/-! # Positively oriented real coordinates on a pure complex atlas

The real basis has order x₁,y₁,…,xₙ,yₙ. Its change of index is just a
cast of the dimension, so this choice also fixes the sign for forms.
-/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600

namespace ANNS.ChapterIII.ComplexGeometry.Atlas.Pure
open ComplexTangent Bidegree ANNS.EmbeddedBoundary ANNS.BoxFormStokes

theorem pairedSize (d : ℕ) : 2*d+1+1 = (d+1)*2 := by omega

def pairedCoords (d : ℕ) : H (d+1) ≃L[ℝ] Model (2*d+1) :=
  ((Frame.pairedBasis (d+1)).reindex (finCongr (pairedSize d)).symm).equivFun.toContinuousLinearEquiv

variable {X : Type} [TopologicalSpace X] {AX : Atlas X} {d : ℕ}

theorem pairedCoords_apply (j : Fin (2*d+1+1)) :
    pairedCoords d (Frame.pairedBasis (d+1) (finCongr (pairedSize d) j)) = Pi.single j 1 := by
  let e := (Frame.pairedBasis (d+1)).reindex (finCongr (pairedSize d)).symm
  have h : e j = Frame.pairedBasis (d+1) (finCongr (pairedSize d) j) := by
    rw [Module.Basis.reindex_apply]; rfl
  rw [← h]
  change e.equivFun (e j) = _
  funext k
  simp [Pi.single_apply,eq_comm]

theorem pairedCoords_symm (j : Fin (2*d+1+1)) :
    (pairedCoords d).symm (Pi.single j 1) =
      Frame.paired (d+1) (finCongr (pairedSize d) j) := by
  rw [← pairedCoords_apply j, ContinuousLinearEquiv.symm_apply_apply,Frame.pairedBasis_apply]

variable (b : AX.Pure (d+1))

def pairedBox (p : X) :
    letI := b.charted
    Box (H (d+1)) X (2*d+1) := by
  letI := b.charted
  letI := b.real ∞
  have h := SmoothSlices.linear_chart (E := H (d+1)) (A := b.coord p)
    (contMDiffOn_chart (x := p)) (contMDiffOn_chart_symm (x := p)) (pairedCoords d)
  exact ⟨(b.coord p).transHomeomorph (pairedCoords d).toHomeomorph,h.1,h.2⟩

theorem pairedBox_jac (p q : X) {y : X}
    (hp : y ∈ (b.coord p).source) (hq : y ∈ (b.coord q).source) :
    letI := b.charted
    0 < (b.pairedBox p).jac (b.pairedBox q) y := by
  let := b.charted
  let L := pairedCoords d
  let z := L (b.coord p y)
  have hz : L.symm z ∈ ((b.coord p).symm.trans (b.coord q)).source := by
    rw [show L.symm z = b.coord p y from L.symm_apply_apply _]
    refine ⟨(b.coord p).map_source hp,?_⟩
    change (b.coord p).symm (b.coord p y) ∈ (b.coord q).source
    rwa [(b.coord p).left_inv hp]
  have hu := (transition (b.admitted p) (b.admitted q)).forward _ hz
  have he := (hu.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hc := L.hasFDerivAt.comp z (he.comp z L.symm.hasFDerivAt)
  change 0 < LinearMap.det (fderiv ℝ
    (L ∘ ((b.coord p).symm.trans (b.coord q)) ∘ L.symm) z).toLinearMap
  rw [hc.fderiv]
  exact (b.orientation p q hz).trans_eq (LinearMap.det_conj
    (fderiv ℝ ((b.coord p).symm.trans (b.coord q)) (L.symm z)).toLinearMap
    L.toLinearEquiv).symm

def positiveAtlas :
    letI := b.charted
    PositiveAtlas (H (d+1)) X (2*d+1) := by
  letI := b.charted
  exact ⟨b.pairedBox,b.mem,fun p q _ hp hq => b.pairedBox_jac p q hp hq⟩

theorem positiveAtlas_ref (p : X) :
    letI := b.charted
    (b.positiveAtlas.ref p).e =
      (b.coord p).transHomeomorph (pairedCoords d).toHomeomorph := rfl

end ANNS.ChapterIII.ComplexGeometry.Atlas.Pure
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.pairedCoords_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.pairedCoords_symm
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.positiveAtlas
