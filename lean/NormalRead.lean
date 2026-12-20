module
public import NormalReflection
public import LevelOrientation

/-! # Reading a smooth normal parametrization in an ambient real box -/

@[expose] public section
noncomputable section
open Function Filter Topology Set
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 7100

namespace ANNS.BoxFormStokes.Polar
open ANNS.ChapterIII.ComplexTangent ANNS.EmbeddedBoundary
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace (H d) Y]
    [TopologicalSpace M] [ChartedSpace E M]
    (p : Y) (a : Box E M (2*d+1))

local notation "JR" => 𝓘(ℝ,Model (2*d+1))
local notation "JD" => ModelWithCorners.prod 𝓘(ℝ,H d) 𝓘(ℝ,ℂ)
local notation "JM" => 𝓘(ℝ,E)

def decode (w : Model (2*d+1)) : Y × ℂ :=
  ((chartAt (H d) p).symm (cartesian d w).1,(cartesian d w).2)

def encode (w : Y × ℂ) : Model (2*d+1) :=
  (cartesian d).symm (chartAt (H d) p w.1,w.2)

def read (f : Y × ℂ → M) : Model (2*d+1) → Model (2*d+1) := a.e ∘ f ∘ decode p

theorem decode_encode {w : Y × ℂ} (hw : w.1 ∈ (chartAt (H d) p).source) :
    decode p (encode (d := d) p w) = w := by
  rw [decode,encode,ContinuousLinearEquiv.apply_symm_apply,
    (chartAt (H d) p).left_inv hw]

theorem encode_decode {z : Model (2*d+1)} (hz : (cartesian d z).1 ∈ (chartAt (H d) p).target) :
    encode (d := d) p (decode p z) = z := by
  rw [encode,decode,(chartAt (H d) p).right_inv hz,
    Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]

theorem decode_reflect (s : Bool) (w : Model (2*d+1)) :
    decode p (reflect d s w) = ((decode p w).1,normal s (decode p w).2) := by
  rw [decode,reflect_base]
  rfl

variable [IsManifold 𝓘(ℝ,H d) ∞ Y]

theorem smooth_decode {z : Model (2*d+1)} (hz : (cartesian d z).1 ∈ (chartAt (H d) p).target) :
    ContMDiffAt JR JD ∞ (decode p) z := by
  have h := (contMDiffOn_chart_symm (I := 𝓘(ℝ,H d)) (x := p) (n := ∞)).contMDiffAt
    ((chartAt (H d) p).open_target.mem_nhds hz)
  exact (h.comp z (cartesian d).contDiff.fst.contMDiff.contMDiffAt).prodMk
    (cartesian d).contDiff.snd.contMDiff.contMDiffAt

theorem smooth_encode {w : Y × ℂ} (hw : w.1 ∈ (chartAt (H d) p).source) :
    ContMDiffAt JD JR ∞ (encode (d := d) p) w := by
  have h := (contMDiffOn_chart (I := 𝓘(ℝ,H d)) (x := p) (n := ∞)).contMDiffAt
    ((chartAt (H d) p).open_source.mem_nhds hw)
  exact (cartesian d).symm.contDiff.contMDiff.contMDiffAt.comp w
    ((h.comp w contMDiff_fst.contMDiffAt).prodMk_space contMDiff_snd.contMDiffAt)

theorem nonsingular {f : Y × ℂ → M} {g : M → Y × ℂ}
    (ha : f (p,0) ∈ a.e.source)
    (hf : ContMDiffAt JD JM ∞ f (p,0)) (hg : ContMDiffAt JM JD ∞ g (f (p,0)))
    (he : g ∘ f =ᶠ[𝓝 (p,0)] id) :
    let z := encode (d := d) p (p,0)
    ContDiffAt ℝ ∞ (read p a f) z ∧ (fderiv ℝ (read p a f) z).det ≠ 0 := by
  intro z
  have hz : (cartesian d z).1 ∈ (chartAt (H d) p).target := by
    rw [show cartesian d z = (chartAt (H d) p p,0) from (cartesian d).apply_symm_apply _]
    exact (chartAt (H d) p).map_source (mem_chart_source _ _)
  have hp : decode p z = (p,0) := decode_encode (d := d) p (mem_chart_source _ _)
  have hd := smooth_decode p hz
  have hfa : ContMDiffAt JD JM ∞ f (decode p z) := by rwa [hp]
  have hA : (f ∘ decode p) z ∈ a.e.source := by rwa [comp_apply,hp]
  have hm := hfa.comp z hd
  have hw : ContDiffAt ℝ ∞ (read p a f) z := contMDiffAt_iff_contDiffAt.mp
    ((a.fwd.contMDiffAt (a.e.open_source.mem_nhds hA)).comp z hm)
  have hr : read p a f z = a.e (f (p,0)) := by simp only [read,comp_apply,hp]
  have hb : ContDiffAt ℝ ∞ (encode (d := d) p ∘ g ∘ a.e.symm) (read p a f z) := by
    rw [hr]
    have hq : ContMDiffAt JM JD ∞ g (a.e.symm (a.e (f (p,0)))) := by rwa [a.e.left_inv ha]
    have hk : (g ∘ a.e.symm) (a.e (f (p,0))) = (p,0) := by
      rw [comp_apply,a.e.left_inv ha]
      exact he.eq_of_nhds
    have hx : ((g ∘ a.e.symm) (a.e (f (p,0)))).1 ∈ (chartAt (H d) p).source := by
      rw [hk]; exact mem_chart_source _ _
    exact contMDiffAt_iff_contDiffAt.mp ((smooth_encode (d := d) p hx).comp _
      (hq.comp _ (a.inv.contMDiffAt (a.e.open_target.mem_nhds (a.e.map_source ha)))))
  refine ⟨hw,jac_ne_of_local_inverse (hw.differentiableAt (by simp))
    (hb.differentiableAt (by simp)) ?_⟩
  have ht : ∀ᶠ w in 𝓝 z, (cartesian d w).1 ∈ (chartAt (H d) p).target :=
    (cartesian d).continuous.fst.continuousAt.preimage_mem_nhds
      ((chartAt (H d) p).open_target.mem_nhds hz)
  rw [← hp] at he
  filter_upwards [ht,hd.continuousAt.eventually he,
    hm.continuousAt.preimage_mem_nhds (a.e.open_source.mem_nhds hA)] with w hw he' hk
  change encode (d := d) p (g (a.e.symm (a.e ((f ∘ decode p) w)))) = w
  rw [a.e.left_inv hk,show g ((f ∘ decode p) w) = decode p w from he',encode_decode p hw]

end ANNS.BoxFormStokes.Polar
#print axioms ANNS.BoxFormStokes.Polar.nonsingular
