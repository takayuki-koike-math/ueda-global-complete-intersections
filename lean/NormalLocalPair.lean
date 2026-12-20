module

public import NormalMovingKernel

/-! # Local smooth orthonormal frames in the normal bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "JY" => 𝓘(ℝ,F)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)

namespace LocalPair

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] (i : Y → M) (p : Y)

def lift (u : F → E) (y : Y) : TangentBundle 𝓘(ℝ,E) M :=
  (decode F E i p (chartAt F p y,u (chartAt F p y))).2

def field (u : F → E) (y : Y) : TangentSpace 𝓘(ℝ,E) (i y) := (lift F E i p u y).snd

end LocalPair

open LocalPair

variable (p : Y)
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
include hi in
private theorem lift_normal {u : F → E}
    (hu : ∀ᶠ x in 𝓝 (chartAt F p p), constraint g F i p x (u x) = 0) :
    ∀ᶠ y in 𝓝 p, (y,LocalPair.lift F E i p u y) ∈ normalSet g F i := by
  have hc := (chartAt F p).continuousAt (mem_chart_source _ _)
  filter_upwards [hc.eventually (param_regular hi p),hc.eventually hu,
    (chartAt F p).open_source.mem_nhds (mem_chart_source _ _)] with y hy hv hc'
  have h := (constraint_iff g hi p hy.1 hy.2.1 hy.2.2 _).mpr hv
  have he : decode F E i p (chartAt F p y,u (chartAt F p y)) =
      (y,LocalPair.lift F E i p u y) := Prod.ext ((chartAt F p).left_inv hc') rfl
  rwa [he] at h

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
include hi in
private theorem field_smooth {u : F → E}
    (hu : ∀ᶠ x in 𝓝 (chartAt F p p), ContDiffAt ℝ ∞ u x ∧ constraint g F i p x (u x) = 0) :
    ∀ᶠ y in 𝓝 p, ContMDiffAt JY JT ∞ (fun t => (⟨i t,field F E i p u t⟩ : TM)) y ∧
      field F E i p u y ∈ perpendicular g F i y := by
  have hc := (chartAt F p).continuousAt (mem_chart_source _ _)
  have hn := lift_normal g hi p (hu.mono fun _ h => h.2)
  filter_upwards [hc.eventually (param_regular hi p),hc.eventually hu,
    (chartAt F p).open_source.mem_nhds (mem_chart_source _ _),eventually_eventually_nhds.mpr hn]
    with y hy hv hcy hny
  refine ⟨?_,(mem_perpendicular g _ _).mpr hny.self_of_nhds.2⟩
  let x := chartAt F p y
  have hp : ContDiffAt ℝ ∞ (fun w : F => (paramMap E F i p w,u w)) x :=
    hy.2.2.prodMk hv.1
  have hd := smooth_back (zeroVector (E:=E) (i p)) (z := (paramMap E F i p x,u x))
    ((TangentBundle.mem_chart_target_iff _ _).mpr ((chartAt E (i p)).map_source hy.2.1))
  have hchart := (contMDiffOn_chart (I:=JY) (x:=p) (n:=∞)).contMDiffAt
    ((chartAt F p).open_source.mem_nhds hcy)
  have h : ContMDiffAt JY JT ∞ (LocalPair.lift F E i p u) y :=
    (hd.comp x hp.contMDiffAt).comp y hchart
  apply h.congr_of_eventuallyEq
  filter_upwards [hny] with t ht
  exact congrArg (fun m : M => (⟨m,field F E i p u t⟩ : TM)) ht.1.symm

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
include hi in
private theorem field_metric (u v : F → E) :
    ∀ᶠ y in 𝓝 p, g.inner (i y) (field F E i p u y) (field F E i p v y) =
      localForm g (i p) (paramMap E F i p (chartAt F p y)) (u (chartAt F p y)) (v (chartAt F p y)) := by
  have hc := (chartAt F p).continuousAt (mem_chart_source _ _)
  filter_upwards [hc.eventually (param_regular hi p),
    (chartAt F p).open_source.mem_nhds (mem_chart_source _ _)] with y hy hc'
  let x := chartAt F p y
  have hh : (chartAt E (i p)).symm (paramMap E F i p x) = i y :=
    ((chartAt E (i p)).left_inv hy.2.1).trans (congrArg i ((chartAt F p).left_inv hc'))
  have hm := (chartAt E (i p)).map_source hy.2.1
  exact (metric_congr g hh _ _ _ _ (back_vector (i p) hm (u x)).symm
    (back_vector (i p) hm (v x)).symm).symm

include hi in
/-- A smooth orthonormal pair of normal fields on a neighbourhood of any chosen point. -/
theorem exists_local_pair (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ u v : (y : Y) → TangentSpace JM (i y),
      ∀ᶠ y in 𝓝 p, ContMDiffAt JY JT ∞ (fun t => (⟨i t,u t⟩ : TM)) y ∧
        ContMDiffAt JY JT ∞ (fun t => (⟨i t,v t⟩ : TM)) y ∧
        u y ∈ perpendicular g F i y ∧ v y ∈ perpendicular g F i y ∧
        g.inner (i y) (u y) (u y) = 1 ∧ g.inner (i y) (v y) (v y) = 1 ∧
        g.inner (i y) (u y) (v y) = 0 := by
  let a := paramMap E F i p
  let B := fun x => localForm g (i p) (a x)
  have hA : ∀ᶠ x in 𝓝 (chartAt F p p), ContDiffAt ℝ ∞ (fderiv ℝ a) x :=
    (param_smooth hi p).mono fun _ h => h.fderiv_right (m:=∞) (by simp)
  have hB : ∀ᶠ x in 𝓝 (chartAt F p p), ContDiffAt ℝ ∞ B x := by
    filter_upwards [param_regular hi p] with x hx
    exact ((localForm_smooth g (i p)).contDiffAt ((chartAt E (i p)).open_target.mem_nhds
      ((chartAt E (i p)).map_source hx.2.1))).comp x (f:=a) (g:=localForm g (i p)) hx.2.2
  have hm := (chartAt E (i p)).map_source (param_regular hi p).self_of_nhds.2.1
  obtain ⟨u,v,h⟩ := MovingKernel.pair hA (constraint_smooth g hi p) hB
    (constraint_injective g hi p) ((coordinateMetric g (i p)).symmetric _ hm)
    ((coordinateMetric g (i p)).positive _ hm) hdim
  refine ⟨field F E i p u,field F E i p v,?_⟩
  have hc := (chartAt F p).continuousAt (mem_chart_source _ _)
  filter_upwards [field_smooth g hi p (u:=u) (h.mono (fun _ H => ⟨H.1,H.2.2.1⟩)),
    field_smooth g hi p (u:=v) (h.mono (fun _ H => ⟨H.2.1,H.2.2.2.1⟩)),
    field_metric g hi p u u,field_metric g hi p v v,field_metric g hi p u v,hc.eventually h]
    with y hu hv huu hvv huv hy
  refine ⟨hu.1,hv.1,hu.2,hv.2,?_⟩
  rw [huu,hvv,huv]
  exact hy.2.2.2.2

end ANNS.NormalTube
#print axioms ANNS.NormalTube.exists_local_pair