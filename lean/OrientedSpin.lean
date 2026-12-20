import MetricOrientation

/-! # Transport of positive Cartesian panels to a locally equal rotated frame -/
namespace ANNS.NormalTube
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary ANNS.ChapterIII.ComplexTangent
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 65536

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace (H d) Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E]
    (V : AngularFrame g (H d) i) (A : PositiveAtlas E M (2*d+1)) (p : Y)

namespace AngularFrame


namespace Oriented
variable {V A p} {U : Set Y} {r t : ℝ} (D : V.Oriented A p U r)


variable {W : AngularFrame g (H d) i}

include D in
theorem transfer (he : ∀ y ∈ U, ∀ z : ℂ, W.e (y,z) = V.e (y,z)) :
    W.Oriented A p U r := by
  refine ⟨D.opened,D.mem,D.sub,?_,?_,?_⟩
  · intro y hy z
    apply (D.regular y hy z).congr
    filter_upwards [((D.opened).preimage continuous_fst).mem_nhds
      (show (y,z) ∈ Prod.fst ⁻¹' U from hy)] with w hw
    exact (he w.1 hw w.2).symm
  · intro y hy z hz
    apply (D.smooth y hy z hz).congr_of_eventuallyEq
    filter_upwards [(D.opened.preimage continuous_fst).mem_nhds
      (show (y,z) ∈ Prod.fst ⁻¹' U from hy)] with w hw
    exact congrArg (onNormal g (H d) i) (he w.1 hw w.2)
  intro w hw hr
  let z := Polar.encode (d := d) p w
  have hm : (Polar.cartesian d z).1 ∈ (chartAt (H d) p).target := by
    rw [show Polar.cartesian d z = (chartAt (H d) p w.1,w.2)
      from (Polar.cartesian d).apply_symm_apply _]
    exact (chartAt (H d) p).map_source (D.sub hw)
  have hc : ContinuousAt (fun x => (Polar.decode p x).1) z :=
    ((chartAt (H d) p).continuousAt_symm hm).comp
      (f := fun x => (Polar.cartesian d x).1) (Polar.cartesian d).continuous.fst.continuousAt
  have hh : (Polar.decode p z).1 ∈ U := by
    rw [show Polar.decode p z = w from Polar.decode_encode (d := d) p (D.sub hw)]
    exact hw
  have hcart : W.cart A p =ᶠ[𝓝 z] V.cart A p := by
    filter_upwards [hc.preimage_mem_nhds (D.opened.mem_nhds hh)] with x hx
    exact congrArg ((A.ref (i p)).e ∘ onNormal g (H d) i)
      (he (Polar.decode p x).1 hx (Polar.decode p x).2)
  have h := D.positive w hw hr
  have hr' : W.exponentialMap w = V.exponentialMap w :=
    congrArg (onNormal g (H d) i) (he w.1 hw w.2)
  refine ⟨hr' ▸ h.1,h.2.1.congr_of_eventuallyEq hcart,?_⟩
  exact h.2.2.trans_eq (congrArg ContinuousLinearMap.det hcart.fderiv_eq.symm)

include D in
theorem reference_of_eq (he : ∀ y ∈ U, ∀ z : ℂ, W.e (y,z) = V.e (y,z))
    (ht : 0 < t) (hr : t < r)
    (z : Model (2*d)) (hz : z ∈ strip (chartAt (H d) p) period (Polar.angles d))
    (hy : (chart (chartAt (H d) p) (Polar.angles d) z).1 ∈ U) :
    ∃ q : M, W.circle t (chart (chartAt (H d) p) (Polar.angles d) z) ∈ (A.ref q).e.source ∧
      ∃ f : Model (2*d+1) → Model (2*d+1),
        let x := KT3.SerreTube.Face.insert t z
        (A.ref q).e ∘ W.polar (chartAt (H d) p) (Polar.angles d) =ᶠ[𝓝 x] f ∘ Polar.polar ∧
        ContDiffAt ℝ 1 f (Polar.polar x) ∧ 0 < (fderiv ℝ f (Polar.polar x)).det :=
  (D.transfer he).reference ht hr z hz hy

end Oriented
end AngularFrame
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.Oriented.transfer
#print axioms ANNS.NormalTube.AngularFrame.Oriented.reference_of_eq
