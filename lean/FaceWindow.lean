import NormalJacobian
import FaceStrip

/-! # A half-open angular parametrization of an ANNS face

Each angular point is counted exactly once, including the seam. No
preimage, injectivity or surjectivity data for the composite of the ambient
boundary chart and the angular coordinates have to be supplied. -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6200

variable {Y : Type} [TopologicalSpace Y] {X E : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} {m n : ℕ} (P : Patch E Ω n)
    (Γ : Y × ℝ → X) (I : Set ℝ)

/-- The boundary map is global. The current patch has only to see the
points in its ambient open set. -/
structure Window : Prop where
  cont : ∀ p, Γ p ∈ P.ambient → ContinuousAt Γ p
  on_face : ∀ p, Γ p ∈ P.ambient → Γ p ∈ Ω ∧ P.coord (Γ p) 0 = 0
  one : InjOn Γ (univ ×ˢ I)
  onto : ∀ z ∈ domain P, ∃ p ∈ univ ×ˢ I, Γ p = param P z

def σ : Y × ℝ → Space n := tail n ∘ P.coord ∘ Γ

def base : Set (Y × ℝ) := (univ ×ˢ I) ∩ Γ ⁻¹' P.ambient

namespace Window
variable {P Γ I} (W : Window P Γ I)

include W in
theorem point {p : Y × ℝ} (h : Γ p ∈ P.ambient) :
    σ P Γ p ∈ domain P ∧ param P (σ P Γ p) = Γ p := by
  obtain ⟨ho,hz⟩ := W.on_face p h
  have he : Patch.face (σ P Γ p) = P.coord (Γ p) := by
    funext k
    cases k using Fin.cases
    · exact hz.symm
    · rfl
  unfold domain param
  simp only [mem_ofPred_eq,Function.comp_apply,he]
  exact ⟨(P.inverse_maps ⟨ho,h⟩).1,P.param_coord ⟨ho,h⟩⟩

include W in
theorem one_to_one : InjOn (σ P Γ) (base P Γ I) := by
  intro p hp q hq he
  apply W.one hp.1 hq.1
  rw [← (W.point hp.2).2,← (W.point hq.2).2,he]

include W in
theorem image : (σ P Γ) '' (base P Γ I) = domain P := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact (W.point hp.2).1
  · intro z hz
    obtain ⟨p,hp,he⟩ := W.onto z hz
    refine ⟨p,⟨hp,?_⟩,?_⟩
    · change Γ p ∈ P.ambient
      rw [he]
      exact (P.maps (P.face_mem hz)).2
    · change tail n (P.coord (Γ p)) = z
      rw [he,param,Function.comp_apply,P.coord_param (P.face_mem hz)]
      rfl

include W in
theorem continuous : ContinuousOn (σ P Γ) (base P Γ I) :=
  (tail n).continuous.comp_continuousOn
    (P.inverse_smooth.continuousOn.comp (fun p hp => (W.cont p hp.2).continuousWithinAt) (fun _ h => h.2))

variable [MeasurableSpace Y] [BorelSpace Y]

include W in
theorem measurable (hi : MeasurableSet I) : MeasurableSet (base P Γ I) :=
  (MeasurableSet.univ.prod hi).inter
    (show IsOpen (Γ ⁻¹' P.ambient) from isOpen_iff_mem_nhds.mpr fun p hp =>
      (W.cont p hp).preimage_mem_nhds (P.open_ambient.mem_nhds hp)).measurableSet

end Window

variable (c : OpenPartialHomeomorph Y (H m)) (Φ : Space n ≃L[ℝ] H m × ℝ)

def coords (p : Y × ℝ) := Φ.symm (c p.1,p.2)

def windowSet := strip c I Φ ∩ (Γ ∘ chart c Φ) ⁻¹' P.ambient

variable {c Φ P Γ I}

theorem coords_chart {z : Space n} (hz : z ∈ strip c I Φ) :
    coords c Φ (chart c Φ z) = z := by
  change Φ.symm (c (c.symm (Φ z).1), (Φ z).2) = z
  rw [c.right_inv hz.1, Prod.mk.eta,Φ.symm_apply_apply]

theorem chart_coords {p : Y × ℝ} (hp : p.1 ∈ c.source) :
    chart c Φ (coords c Φ p) = p := by
  rw [chart,Function.comp_apply,coords,Φ.apply_symm_apply]
  exact Prod.ext (c.left_inv hp) rfl

theorem chart_cont {z : Space n} (hz : (Φ z).1 ∈ c.target) :
    ContinuousAt (chart c Φ) z :=
  (c.continuousAt_symm hz |>.comp (f := fun z => (Φ z).1) (Φ.continuous.continuousAt.fst)).prodMk_nhds
    Φ.continuous.continuousAt.snd

theorem chart_maps : MapsTo (chart c Φ) (windowSet P Γ I c Φ) (base P Γ I) :=
  fun _ h => ⟨⟨trivial,h.1.2⟩,h.2⟩

namespace Window
variable (W : Window P Γ I) (hc : base P Γ I ⊆ c.source ×ˢ univ)

include hc in
theorem coords_maps : MapsTo (coords c Φ) (base P Γ I) (windowSet P Γ I c Φ) := by
  intro p hp
  have hs := (hc hp).1
  refine ⟨?_,?_⟩
  · change Φ (Φ.symm (c p.1,p.2)) ∈ c.target ×ˢ I
    rw [Φ.apply_symm_apply]
    exact ⟨c.map_source hs,hp.1.2⟩
  · change Γ (chart c Φ (coords c Φ p)) ∈ P.ambient
    rw [chart_coords hs]
    exact hp.2

include W in
theorem meas_window (hi : MeasurableSet I) : MeasurableSet (windowSet P Γ I c Φ) := by
  let U := {z | (Φ z).1 ∈ c.target ∧ Γ (chart c Φ z) ∈ P.ambient}
  have hu : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem ((c.open_target.preimage Φ.continuous.fst).mem_nhds hz.1)
      (((W.cont (chart c Φ z) hz.2).comp (chart_cont hz.1)).preimage_mem_nhds
        (P.open_ambient.mem_nhds hz.2))
  have he : windowSet P Γ I c Φ = strip c I Φ ∩ U := by
    ext z
    exact ⟨fun h => ⟨h.1,h.1.1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  rw [he]
  exact (Φ.continuous.measurable (c.open_target.measurableSet.prod hi)).inter hu.measurableSet

include W in
theorem inj : InjOn (σ P Γ ∘ chart c Φ) (windowSet P Γ I c Φ) := by
  intro x hx y hy he
  have h := W.one_to_one (chart_maps hx) (chart_maps hy) he
  exact (coords_chart hx.1).symm.trans ((congrArg (coords c Φ) h).trans (coords_chart hy.1))

include W hc in
theorem range_eq :
    (σ P Γ ∘ chart c Φ) '' (windowSet P Γ I c Φ) = domain P := by
  rw [image_comp,← W.image]
  apply congrArg (Set.image (σ P Γ))
  refine Subset.antisymm chart_maps.image_subset ?_
  exact fun p hp => ⟨coords c Φ p,coords_maps hc hp,chart_coords (hc hp).1⟩

end Window
end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.Window.point
#print axioms KT3.SerreTube.Face.Window.meas_window
#print axioms KT3.SerreTube.Face.Window.inj
#print axioms KT3.SerreTube.Face.Window.range_eq
