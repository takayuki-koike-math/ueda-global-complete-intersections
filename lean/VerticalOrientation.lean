import AxisDet
import DiskOriented
import PlaneRotation

/-! # Orientation of the change of normal frame at a point -/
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
    [T2Space M] {V W : AngularFrame g (H d) i} {A : PositiveAtlas E M (2*d+1)}
    {p q y : Y} {U S : Set Y} {r : ℝ}
namespace AngularFrame.Oriented

theorem read_positive (D : V.Oriented A p U r) (hr : 0 < r) (hy : y ∈ U)
    (a : M) (h : i y ∈ (A.ref a).e.source) :
    let z := Polar.encode (d := d) p (y,0)
    let g := Polar.read p (A.ref a) V.exponentialMap
    DifferentiableAt ℝ g z ∧ 0 < (fderiv ℝ g z).det := by
  intro z g
  have h0 : ‖(0:ℂ)‖ < r := by rwa [norm_zero]
  obtain ⟨hm,hf,hp⟩ := D.positive (y,0) hy h0
  let P := A.ref (i p)
  let Q := A.ref a
  have hc : ContinuousAt (Polar.decode p) z := by
    have hs : (Polar.cartesian d z).1 ∈ (chartAt (H d) p).target := by
      rw [show Polar.cartesian d z = (chartAt (H d) p y,0) from
        (Polar.cartesian d).apply_symm_apply _]
      exact (chartAt (H d) p).map_source (D.sub hy)
    exact (((chartAt (H d) p).continuousAt_symm hs).comp
      (f := fun x => (Polar.cartesian d x).1) (Polar.cartesian d).continuous.fst.continuousAt).prodMk
      (Polar.cartesian d).continuous.snd.continuousAt
  have hh : Polar.decode p z = (y,0) := Polar.decode_encode (d := d) p (D.sub hy)
  have he : V.cart A p z = P.e (i y) := by
    rw [cart,Polar.read,comp_apply,comp_apply,hh,V.exponentialMap_zero]
  have hg : g =ᶠ[𝓝 z] P.coord Q ∘ V.cart A p := by
    have hs := (D.smooth y hy 0 h0).continuousAt
    rw [← hh] at hs hm
    filter_upwards [(hs.comp hc).preimage_mem_nhds (P.e.open_source.mem_nhds hm)] with x hx
    exact congrArg Q.e (P.e.left_inv hx).symm
  rw [V.exponentialMap_zero] at hm
  have ht : DifferentiableAt ℝ (P.coord Q) (V.cart A p z) := by
    rw [he]
    exact P.diff Q hm h
  have hd := hf.differentiableAt one_ne_zero
  refine ⟨(ht.comp z hd).congr_of_eventuallyEq hg,?_⟩
  rw [hg.fderiv_eq,fderiv_comp z ht hd,he]
  exact (mul_pos (A.pos (i p) a (i y) hm h) hp).trans_eq (LinearMap.det_comp _ _).symm

theorem vertical_positive (Da : V.Oriented A p U r) (Db : W.Oriented A q S r)
    (hr : 0 < r) (hy : y ∈ U ∩ S)
    (L : ℂ →L[ℝ] ℂ) (he : ∀ z, W.e (y,z) = V.e (y,L z))
    (hb : let x := chartAt (H d) q y
          let b := chartAt (H d) p ∘ (chartAt (H d) q).symm
          DifferentiableAt ℝ b x ∧ 0 < (fderiv ℝ b x).det) : 0 < L.det := by
  let c := chartAt (H d) p
  let e := chartAt (H d) q
  let b := c ∘ e.symm
  let x := e y
  let a := A.ref (i y)
  let f := Polar.read p a V.exponentialMap
  let g := Polar.read q a W.exponentialMap
  have h₁ : y ∈ c.source := Da.sub hy.1
  have h₂ : y ∈ e.source := Db.sub hy.2
  have hx : b x = c y := congrArg c (e.left_inv h₂)
  have hf : DifferentiableAt ℝ f ((Polar.cartesian d).symm (b x,0)) ∧
      0 < (fderiv ℝ f ((Polar.cartesian d).symm (b x,0))).det := by
    rw [hx]; exact Da.read_positive hr hy.1 (i y) (A.mem _)
  have hg := Db.read_positive hr hy.2 (i y) (A.mem _)
  refine Polar.vertical_det (f := f) (g := g) (b := b) (x := x)
    L hf.1 hg.1 hb.1 hf.2 hg.2 hb.2 ?_ ?_
  · have hdom : e.symm x ∈ c.source := by rw [show e.symm x = y from e.left_inv h₂]; exact h₁
    filter_upwards [(e.continuousAt_symm (e.map_source h₂)).preimage_mem_nhds
      (c.open_source.mem_nhds hdom)] with w hw
    simp only [f,g,Polar.read,comp_apply,Polar.decode,ContinuousLinearEquiv.apply_symm_apply,
      exponentialMap_zero]
    change a.e (i (c.symm (c (e.symm w)))) = a.e (i (e.symm w))
    rw [c.left_inv (show e.symm w ∈ c.source from hw)]
  · apply Eventually.of_forall
    intro z
    simp only [f,g,Polar.read,comp_apply,Polar.decode,ContinuousLinearEquiv.apply_symm_apply,hx]
    change a.e (V.exponentialMap (c.symm (c y), L z)) =
      a.e (W.exponentialMap (e.symm (e y),z))
    rw [c.left_inv h₁,e.left_inv h₂,exponentialMap,exponentialMap,he]

end AngularFrame.Oriented
end
end ANNS.NormalTube
#print axioms ANNS.NormalTube.AngularFrame.Oriented.read_positive
#print axioms ANNS.NormalTube.AngularFrame.Oriented.vertical_positive
