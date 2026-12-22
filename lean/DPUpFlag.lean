import DPStrictIso
import ANNS.ChapterIII.BlowupDense
import ANNS.ChapterIII.BlowupProper

/-! # §5. The map on a flag after blowing up a point

The two choices of center coordinates are independent. On the exceptional fiber
use the projectivized derivative. At a single point of this fiber it suffices that
the derivative be nonzero on that particular line. This permits lifting local
left inverses as well as immersions. -/
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Up
noncomputable section
variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {A : Atlas Y} {B : Atlas X} {p : Y} {q : X} {n m : ℕ}

variable (D : H (n+1) →L[ℂ] H (m+1)) (E : H (m+1) →L[ℂ] H (n+1))

theorem image_exists (l : Direction n) :
    ∃ k : Direction m, ∀ v ∈ l.submodule, D v ∈ k.submodule := by
  induction l using Projectivization.ind with
  | h u hu =>
    by_cases h : D u = 0
    · refine ⟨reference m, fun v hv => ?_⟩
      rw [Projectivization.submodule_mk,Submodule.mem_span_singleton] at hv
      obtain ⟨t,rfl⟩ := hv
      rw [map_smul,h,smul_zero]
      exact Submodule.zero_mem _
    refine ⟨Projectivization.mk ℂ (D u) h, fun v hv => ?_⟩
    rw [Projectivization.submodule_mk,Submodule.mem_span_singleton] at hv
    obtain ⟨t,rfl⟩ := hv
    rw [map_smul]
    exact Submodule.smul_mem _ _ (mem_line _ _)

def onDir (l : Direction n) : Direction m := (image_exists D l).choose

theorem onDir_mem {l : Direction n} {v : H (n+1)} (hv : v ∈ l.submodule) :
    D v ∈ (onDir D l).submodule := (image_exists D l).choose_spec v hv

theorem onDir_comp (h : Function.LeftInverse E D) (l : Direction n) :
    onDir E (onDir D l) = l := by
  induction l using Projectivization.ind with
  | h u hu =>
    have he := onDir_mem E (onDir_mem D (mem_line u hu))
    rw [h u] at he
    exact (line_eq hu he).symm

theorem nonzero_image (h : Function.LeftInverse E D) (l : Direction n)
    (v : H (m+1)) (hv : v ∈ (onDir D l).submodule) (hn : v ≠ 0) : E v ≠ 0 := by
  induction l using Projectivization.ind with
  | h u hu =>
    have hd := (map_ne_zero_iff D h.injective).mpr hu
    rw [← line_eq hd (onDir_mem D (mem_line u hu)),
      Projectivization.submodule_mk,Submodule.mem_span_singleton] at hv
    obtain ⟨t,rfl⟩ := hv
    rw [map_smul,h u]
    exact fun he => hn (by rw [← map_smul,he,map_zero])

variable (c : Center A p n) (d : Center B q m) (f : Y → X)

def trans := d.e ∘ f ∘ c.e.symm
def der := fderiv ℂ (trans c d f) 0

theorem der_eq : der c d f = c.chart.deriv d.chart f p := by
  unfold der
  rw [← c.zero]
  rfl

theorem analytic (h : f p = q) (hf : A.RegularAt B f p) :
    AnalyticAt ℂ (trans c d f) 0 := by
  have hs : f p ∈ d.e.source := h.symm ▸ d.mem
  rw [← c.zero]
  exact ((Atlas.coordinates c.admitted d.admitted c.mem hs).mp hf).2

variable [T1Space Y] [T1Space X]

def lift (z : c.space) : d.space :=
  place q (f (c.proj z)) (onDir (der c d f) (c.direction z))

theorem proj_lift (z : c.space) : d.proj (lift c d f z) = f (c.proj z) :=
  base_place _ _

theorem lift_exc (h : f p = q) (l : Direction n) :
    lift c d f (c.exceptional l) = d.exceptional (onDir (der c d f) l) := by
  change place q (f p) (onDir (der c d f) l) = _
  rw [h,place,dite_eq_left rfl]
  rfl

theorem line_factor {L : H (n+1) → H (n+1) →L[ℂ] H (m+1)}
    (h : f p = q) (h0 : L 0 = der c d f) (he : ∀ u, L u u = trans c d f u)
    {z : c.space} (hz : z ∈ c.inner.source) {v : H (n+1)}
    (hv : v ∈ (c.direction z).submodule) :
    L (c.e (c.proj z)) v ∈ (d.direction (lift c d f z)).submodule := by
  by_cases hp : c.proj z = p
  · rw [hp,c.zero,h0]
    obtain ⟨l,rfl⟩ : z ∈ Set.range c.exceptional := by rw [← c.over_center]; exact hp
    rw [lift_exc c d f h]
    exact onDir_mem _ hv
  have hn := mt (c.eq_iff (c.in_inner.mp hz)).mp hp
  rw [← line_eq hn (c.mem_direction z),Projectivization.submodule_mk,
    Submodule.mem_span_singleton] at hv
  obtain ⟨t,rfl⟩ := hv
  rw [map_smul,he,trans,Function.comp_apply,Function.comp_apply,c.e.left_inv (c.in_inner.mp hz),
    ← proj_lift c d f z]
  exact Submodule.smul_mem _ _ (d.mem_direction _)

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.onDir_comp
#print axioms KT3.CI.DP.Up.nonzero_image
#print axioms KT3.CI.DP.Up.proj_lift
#print axioms KT3.CI.DP.Up.line_factor
