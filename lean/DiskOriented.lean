import NormalRead
import DiskInverse
import DiskPanel

/-! # A positively oriented Cartesian normal chart and its polar parametrization -/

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

def orient (s : Bool) : AngularFrame g (H d) i where
  e := ((Equiv.refl Y).prodCongr (Polar.normal s).toEquiv).trans V.e
  base w := V.base (w.1,Polar.normal s w.2)
  length w := (V.length (w.1,Polar.normal s w.2)).trans (Polar.normal_norm s w.2)

def cart : Model (2*d+1) → Model (2*d+1) :=
  Polar.read p (A.ref (i p)) V.exponentialMap

theorem cart_orient (s : Bool) :
    (V.orient s).cart A p = V.cart A p ∘ Polar.reflect d s := by
  funext w
  simp only [cart,Polar.read,comp_apply,Polar.decode_reflect]
  rfl

structure Oriented (U : Set Y) (r : ℝ) : Prop where
  opened : IsOpen U
  mem : p ∈ U
  sub : U ⊆ (chartAt (H d) p).source
  regular : ∀ y ∈ U, ∀ z : ℂ, ContinuousAt V.e (y,z)
  smooth : ∀ y ∈ U, ∀ z : ℂ, ‖z‖ < r →
    ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,H d) 𝓘(ℝ,ℂ)) 𝓘(ℝ,E) ∞ V.exponentialMap (y,z)
  positive : ∀ w : Y × ℂ, w.1 ∈ U → ‖w.2‖ < r →
    V.exponentialMap w ∈ (A.ref (i p)).e.source ∧
    ContDiffAt ℝ 1 (V.cart A p) (Polar.encode (d := d) p w) ∧
    0 < (fderiv ℝ (V.cart A p) (Polar.encode (d := d) p w)).det

theorem cart_polar :
    (A.ref (i p)).e ∘ V.polar (chartAt (H d) p) (Polar.angles d) =
      V.cart A p ∘ Polar.polar := by
  funext w
  simp only [cart,Polar.read,comp_apply,Polar.decode,Polar.cartesian_polar]
  rfl

end AngularFrame

namespace DiskTube

variable [T2Space M] [IsManifold 𝓘(ℝ,H d) ∞ Y] (T : DiskTube g (H d) i)

theorem oriented_exponential (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,H d) 𝓘(ℝ,E) ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ (H d) + 2) :
    ∃ (W : AngularFrame g (H d) i) (S : Set Y) (r : ℝ),
      0 < r ∧ r ≤ T.bound ∧ W.Oriented A p S r := by
  obtain ⟨W,U,ho,hp,hc,hx⟩ := T.exists_local_inverse_closed hi hdim p
  have hz : ‖(0 : ℂ)‖ < T.bound := by rw [norm_zero]; exact T.pos
  obtain ⟨hf,hg,_⟩ := hx (p,0) hp hz.le
  have ha : W.exponentialMap (p,0) ∈ (A.ref (i p)).e.source := by
    rw [W.exponentialMap_zero]; exact A.mem _
  obtain ⟨hs,hn⟩ := Polar.nonsingular p (A.ref (i p)) ha hf hg
    (W.exponentialMap_left_germ T hz)
  have hz' : (Polar.cartesian d (Polar.encode (d := d) p (p,0))).2 = 0 := by
    rw [Polar.encode,ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨s,hpos⟩ := Polar.choose_orientation hz' (hs.of_le (by simp)) hn
  let B := W.orient s
  have hframe : ∀ y ∈ U, ∀ z : ℂ, ContinuousAt B.e (y,z) := by
    intro y hy z
    exact (hc y hy (Polar.normal s z)).comp (f := fun w : Y × ℂ => (w.1,Polar.normal s w.2))
      (continuous_fst.prodMk ((Polar.normal s).continuous.comp continuous_snd)).continuousAt
  have hBs : ∀ y ∈ U, ∀ z : ℂ, ‖z‖ < T.bound →
      ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,H d) 𝓘(ℝ,ℂ)) 𝓘(ℝ,E) ∞ B.exponentialMap (y,z) := by
    intro y hy z hz
    have h := (hx (y,Polar.normal s z) hy ((Polar.normal_norm s z).trans_le hz.le)).1
    exact h.comp (y,z) (f := fun w : Y × ℂ => (w.1,Polar.normal s w.2))
      (contMDiff_fst.contMDiffAt.prodMk
        ((Polar.normal s).contDiff.contMDiff.contMDiffAt.comp _ contMDiff_snd.contMDiffAt))
  have hB := (hBs p hp 0 hz).continuousAt
  have hm : B.exponentialMap (p,0) ∈ (A.ref (i p)).e.source := by
    rw [B.exponentialMap_zero]; exact A.mem _
  have he := Polar.smooth_encode (d := d) p (w := (p,0)) (mem_chart_source _ _)
  have h := (hB.preimage_mem_nhds ((A.ref (i p)).e.open_source.mem_nhds hm))
  have hp' := (he.continuousAt.eventually hpos).and (show ∀ᶠ w in 𝓝 (p,(0:ℂ)),
      B.exponentialMap w ∈ (A.ref (i p)).e.source from h)
  obtain ⟨S,Z,hS,hmS,hZ,hmZ,hSZ⟩ := mem_nhds_prod_iff'.mp hp'
  obtain ⟨r,hr,hZ'⟩ := Metric.mem_nhds_iff.mp (hZ.mem_nhds hmZ)
  let c := chartAt (H d) p
  refine ⟨B,S ∩ U ∩ c.source,min r T.bound,lt_min hr T.pos,min_le_right _ _,
    (hS.inter ho).inter c.open_source,⟨⟨hmS,hp⟩,mem_chart_source _ _⟩,inter_subset_right,
    fun y hy => hframe y hy.1.2,
    fun y hy z hz => hBs y hy.1.2 z (lt_min_iff.mp hz).2,?_⟩
  intro w hw hw'
  have hq := hSZ (show w ∈ S ×ˢ Z from ⟨hw.1.1,hZ' (mem_ball_zero_iff.mpr (lt_min_iff.mp hw').1)⟩)
  refine ⟨hq.2,?_⟩
  rw [show B.cart A p = _ from W.cart_orient A p s]
  exact hq.1

end DiskTube
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.cart_polar
#print axioms ANNS.NormalTube.DiskTube.oriented_exponential
