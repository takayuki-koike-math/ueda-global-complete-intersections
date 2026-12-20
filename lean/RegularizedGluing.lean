import LaurentParallelPatch
import ExteriorGlue
import ExteriorCutoff
import ScalarCovariantPullback

/-! # Descent of the regularized derivative across the divisor
The primitive is compared only off Z. No agreement of the extended
derivatives at points of Z is required as input. -/

namespace KT3.SerreTube
open Set Step2Flat
open Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5000

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p : ℕ} (α : Section (E := E) (M := M) 1) (Z : Set M)


structure Piece (p : ℕ) where
  j : C.Index
  P : LaurentParallelPatch (coordinate (C.chart j) α) p
  target : P.U ⊆ (C.chart j).target
  regular : ∀ z ∈ P.U, z ∈ P.V ↔ (C.chart j).symm z ∉ Z

namespace Piece
variable {C α Z} (L D : Piece C α Z p)

def A : LocalBranch E M p where
  c := C.chart L.j
  hc := C.modelCover.chart_smooth L.j
  T := L.P.V
  openT := L.P.hv
  target := L.P.sub.trans L.target
  value := L.P.A
  smooth := L.P.smooth_A

def B : LocalBranch E M (p+1) where
  c := C.chart L.j
  hc := C.modelCover.chart_smooth L.j
  T := L.P.U
  openT := L.P.ho
  target := L.target
  value := L.P.B
  smooth := L.P.smooth_B

theorem B_agrees (h : L.A.Agrees D.A) : L.B.Agrees D.B := by
  intro y hy hx
  let t := L.B.c.symm.trans D.B.c
  have ht : y ∈ t.source := ⟨L.target hy,hx.1⟩
  have hd : t y ∈ D.P.U := hx.2
  have hs := SmoothChartLocalLp.transition_smooth L.B.c D.B.c L.B.hc D.B.hc
  refine FormPullback.extension_change (α := coordinate L.B.c α)
    (β := coordinate D.B.c α) (A := L.P.A) (D := D.P.A) (L.P.dense hy)
    (hs.contDiffAt (t.open_source.mem_nhds ht))
    (L.P.smooth_B.continuousOn.continuousAt (L.P.ho.mem_nhds hy))
    (D.P.smooth_B.continuousOn.continuousAt (D.P.ho.mem_nhds hd)) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (t.open_source.mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds ((t.continuousAt ht).preimage_mem_nhds
      (D.P.ho.mem_nhds hd))] with z hz he hu
  have hv : t z ∈ D.P.V := by
    apply (D.regular _ hu).mpr
    change D.B.c.symm (D.B.c (L.B.c.symm z)) ∉ Z
    rw [D.B.c.left_inv (show L.B.c.symm z ∈ D.B.c.source from he.2)]
    exact (L.regular z (L.P.sub hz)).mp hz
  refine ⟨hs.contDiffAt (t.open_source.mem_nhds he),
    (D.P.smooth_A.contDiffAt (D.P.hv.mem_nhds hv)).differentiableAt (by simp),
    coordinate_transition _ _ L.B.hc D.B.hc α he,?_,
    L.P.derivative_A z hz,D.P.derivative_A _ hv⟩
  filter_upwards [L.P.hv.mem_nhds hz,t.open_source.mem_nhds he,
    (t.continuousAt he).preimage_mem_nhds (D.P.hv.mem_nhds hv)] with w hw ht' hv'
  exact h w hw ⟨ht'.2,hv'⟩

end Piece
end
end KT3.SerreTube
#print axioms KT3.SerreTube.Piece.B_agrees
