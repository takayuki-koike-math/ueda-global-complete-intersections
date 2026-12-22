import DPKahlerLift

/-! # The punctured metric in source and target coordinates -/

open TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open OneOne Jacobian NormalCoordinates Matrix
open scoped Matrix ComplexOrder ContDiff
namespace Kahler
open Plurisubharmonic Plurisubharmonic.Strict
open AnalyticGeometry.Exhaustion
open Ohsawa (kernel)

open Atlas Atlas.Pure
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X}

variable [T1Space X] (c : Center A p n) {b : A.Pure (n+1)}
    (g : Fundamental.Metric b) (a t : ℝ)

def modified : H (n+1) → Mat (n+1) :=
  b.matrixIn g.val c.e + matrix (t • (pole a : H (n+1) → ℝ))

def reference (x : c.space) : Mat (n+1) :=
  if c.proj x ∈ c.e.source then
    liftMatrix (c.pure b) c.proj c.e (modified c g a t) x
  else
    liftMatrix (c.pure b) c.proj (b.coord (c.proj x))
      (b.matrixIn g.val (b.coord (c.proj x))) x

theorem inside (i : Fin (n+1)) {z : H (n+1)} (hz : z ∈ (raw c i).target) :
    (c.pure b).matrixIn (reference c g a t) (raw c i) z =
      pullMetric (modified c g a t) (panel i) z := by
  let d := raw c i
  have hx := d.map_target hz
  have hy : c.proj (d.symm z) ∈ c.e.source := hx.1
  have he := lift_at (c.pure b) c.proj c.e (modified c g a t) c.regular
    c.admitted (raw_admitted c i) hx hy
  rw [d.right_inv hz] at he
  change pull (reference c g a t (d.symm z)) _ = _
  rw [reference,ite_eq_left hy]
  refine he.trans ?_
  have hr : c.e ∘ c.proj ∘ d.symm =ᶠ[𝓝 z] panel i :=
    (d.open_target.eventually_mem hz).mono fun _ h => raw_projection c i h
  unfold pullMetric jacobian
  rw [hr.eq_of_nhds,hr.fderiv_eq]

def far (x : X) : Prop := x ∈ c.e.source → a / 2 < FubiniStudy.sq (c.e x)

theorem reference_far {x : c.space} (ha : 0 < a) (h : far c a (c.proj x)) :
    reference c g a t x =
      liftMatrix (c.pure b) c.proj (b.coord (c.proj x))
        (b.matrixIn g.val (b.coord (c.proj x))) x := by
  unfold reference
  split
  next hx =>
    refine Eq.trans ?_ (lift_base (c.pure b) c.proj c.e b g c.regular c.admitted hx)
    have hs : c.e (c.proj x) ≠ 0 := by
      intro he
      have ht := h hx
      rw [he] at ht
      simp [FubiniStudy.sq] at ht
      linarith
    have hm := matrix_smul ((pole_smooth a hs).of_le (by simp)) t
    rw [zero_pole ha (h hx),smul_zero] at hm
    unfold liftMatrix modified
    rw [Pi.add_apply,hm,add_zero]
  rfl

theorem outside (x : X) {z : H (n+1)} (hz : z ∈ (outer c b x).target)
    (ha : 0 < a) (hf : far c a (c.proj ((outer c b x).symm z))) :
    (c.pure b).matrixIn (reference c g a t) (outer c b x) z = b.matrixIn g.val (b.coord x) z := by
  let d := outer c b x
  have hx := d.map_target hz
  have hy : c.proj (d.symm z) ∈ (b.coord x).source := hx.2
  have he := lift_at (c.pure b) c.proj (b.coord x) (b.matrixIn g.val (b.coord x)) c.regular
    (b.admitted x) (outer_admitted c b x) hx hy
  rw [d.right_inv hz] at he
  change pull (reference c g a t (d.symm z)) _ = _
  rw [reference_far c g a t ha hf,← lift_base (c.pure b) c.proj (b.coord x) b g
      c.regular (b.admitted x) hy]
  refine he.trans ?_
  have hr : b.coord x ∘ c.proj ∘ d.symm =ᶠ[𝓝 z] id :=
    (d.open_target.eventually_mem hz).mono fun _ h => d.right_inv h
  change pull (b.matrixIn g.val (b.coord x) ((b.coord x ∘ c.proj ∘ d.symm) z))
    (hol (b.coord x ∘ c.proj ∘ d.symm) z) = _
  have e : hol (b.coord x ∘ c.proj ∘ d.symm) z = 1 := by
    unfold hol
    rw [hr.fderiv_eq]
    exact hol_id z
  rw [hr.eq_of_nhds,e]
  simp [pull]

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.inside
#print axioms KT3.CI.DP.Blow.Kahler.reference_far
#print axioms KT3.CI.DP.Blow.Kahler.outside
