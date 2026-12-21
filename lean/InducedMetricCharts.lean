import ANNS.ChapterIII.HolomorphicImmersion
import ANNS.ChapterIII.KahlerCondition

/-! # Intrinsic pullback of metric matrices

The pullback is first evaluated in the distinguished point frames.
The chain rule identifies its coefficients in any two admitted charts
on the whole overlap of their domains.
-/

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent OneOne NormalCoordinates Matrix Filter
open scoped Topology ContDiff Matrix ComplexOrder

namespace KT3.InducedMetric
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {AX : Atlas X} {A : Atlas Y} {n m : ℕ} {F : Y → X}
    {bx : AX.Pure n} (by' : A.Pure m) (hf : A.Immersion AX F)
    (gx : Fundamental.Metric bx)
    {c : OpenPartialHomeomorph X (H n)} {d : OpenPartialHomeomorph Y (H m)}
    {y : Y} {z : H m}


def differential (b : AX.Pure n) (f : Y → X) (p : Y) : Matrix (Fin n) (Fin m) ℂ :=
  Jacobian.hol (b.coord (f p) ∘ f ∘ (by'.coord p).symm) (by'.coord p p)

include hf in
theorem injective (b : AX.Pure n) (p : Y) :
    Function.Injective (differential by' b F p).mulVec := by
  intro v w he
  rw [differential,Jacobian.hol_mulVec,Jacobian.hol_mulVec] at he
  exact ((Atlas.immersionAt_iff (hf p).1 (by'.admitted p) (b.admitted (F p))
    (by'.mem p) (b.mem (F p))).mp (hf p)) he

include hf in
theorem change (b : AX.Pure n) (hd : A.Admits ⟨m,d⟩) (hc : AX.Admits ⟨n,c⟩)
    (hy : y ∈ d.source) (hx : F y ∈ c.source) :
    differential by' b F y * by'.toPoint d (d y) =
      b.toPoint c (c (F y)) * Jacobian.hol (c ∘ F ∘ d.symm) (d y) := by
  have h₁ := (Atlas.coordinates hd hc hy hx).mp (hf y).1
  have h₂ := (Atlas.coordinates (by'.admitted y) (b.admitted (F y))
    (by'.mem y) (b.mem (F y))).mp (hf y).1
  have hs := (Atlas.coordinates hd (by'.admitted y) hy (by'.mem y)).mp (A.identity y)
  have ht := (Atlas.coordinates hc (b.admitted (F y)) hx (b.mem (F y))).mp (AX.identity (F y))
  have e₁ := Chart.deriv_comp ht h₁ hy hx
  have e₂ := Chart.deriv_comp h₂ hs hy (by'.mem y)
  rw [Atlas.Pure.toPoint,d.left_inv hy,Atlas.Pure.toPoint,c.left_inv hx]
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [← mulVec_mulVec,differential,Jacobian.hol_mulVec]
  exact DFunLike.congr_fun (e₂.symm.trans e₁) _

private theorem pull_comp {l : ℕ} (G : Mat n) (U : Matrix (Fin n) (Fin m) ℂ)
    (V : Matrix (Fin m) (Fin l) ℂ) :
    pull (pull G U) V = pull G (U * V) := by
  simp only [pull,conjTranspose_mul,transpose_transpose,Matrix.mul_assoc]

def coefficients (f : Y → X) : Y → Mat m :=
  fun p => pull (gx.val (f p)) (differential by' bx f p)

include hf in
theorem matrix_point (hd : A.Admits ⟨m,d⟩) (hc : AX.Admits ⟨n,c⟩)
    (hy : y ∈ d.source) (hx : F y ∈ c.source) :
    by'.matrixIn (coefficients by' gx F) d (d y) =
      pull (bx.matrixIn gx.val c (c (F y))) (Jacobian.hol (c ∘ F ∘ d.symm) (d y)) := by
  rw [Atlas.Pure.matrixIn,Atlas.Pure.matrixIn,d.left_inv hy,c.left_inv hx,coefficients,
    pull_comp,pull_comp,change by' hf bx hd hc hy hx]

include hf in
theorem matrix_near (hd : A.Admits ⟨m,d⟩) (hc : AX.Admits ⟨n,c⟩)
    (hz : z ∈ d.target) (hx : F (d.symm z) ∈ c.source) :
    by'.matrixIn (coefficients by' gx F) d =ᶠ[𝓝 z] fun w =>
      pull (bx.matrixIn gx.val c (c (F (d.symm w)))) (Jacobian.hol (c ∘ F ∘ d.symm) w) := by
  have he := ((hf (d.symm z)).1.1.comp (d.continuousAt_symm hz)).eventually
    (c.open_source.eventually_mem hx)
  filter_upwards [d.open_target.eventually_mem hz,he] with w hw hw'
  have e := matrix_point by' hf gx hd hc (d.map_target hw) hw'
  rwa [d.right_inv hw] at e

end
end KT3.InducedMetric

#print axioms KT3.InducedMetric.injective
#print axioms KT3.InducedMetric.change
#print axioms KT3.InducedMetric.matrix_near
