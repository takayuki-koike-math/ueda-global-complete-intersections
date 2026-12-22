import ANNS.ChapterIII.AdjunctionCech
import ANNS.ChapterIII.GoodAlternating

/-! # Jacobian factors in arbitrary source and target charts -/

open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open Jacobian Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y}
    {a a' : OpenPartialHomeomorph X (H n)} {d d' : OpenPartialHomeomorph Y (H n)}
    {x : X}

def jac (a : OpenPartialHomeomorph X (H n)) (d : OpenPartialHomeomorph Y (H n))
    (F : X → Y) (x : X) : ℂ :=
  (hol (d ∘ F ∘ a.symm) (a x)).det

theorem jac_good (h : A.Regular B F) (u : A.Admits ⟨n,a⟩) (v : B.Admits ⟨n,d⟩)
    (hx : x ∈ a.source) (hy : F x ∈ d.source) : A.Good (jac a d F) x := by
  have H : A.Good (fun z => fderiv ℂ (d ∘ F ∘ a.symm) (a z)) x :=
    (good_chart u hx).postcomp ((coordinates u v hx hy).mp (h x)).2.fderiv
  apply good_det (B := fun z => hol (d ∘ F ∘ a.symm) (a z))
  intro i j
  simp only [hol_apply]
  exact good_pi.mp (H.clm_apply (good_const (OneOne.e j))) i

theorem jac_ne (u : A.Admits ⟨n,a⟩) (v : A.Admits ⟨n,a'⟩)
    (hx : x ∈ a.source) (hy : x ∈ a'.source) : jac a a' id x ≠ 0 :=
  (Atlas.Pure.transition u v).det_ne (Atlas.Pure.at_point hx hy)

theorem jac_change (h : A.Regular B F) (u : A.Admits ⟨n,a⟩) (v : B.Admits ⟨n,d⟩)
    (u' : A.Admits ⟨n,a'⟩) (v' : B.Admits ⟨n,d'⟩)
    (hx : x ∈ a.source) (hy : F x ∈ d.source)
    (hx' : x ∈ a'.source) (hy' : F x ∈ d'.source) :
    jac d d' id (F x) * jac a d F x = jac a' d' F x * jac a a' id x := by
  have hj := (coordinates u v hx hy).mp (h x)
  have hk := (coordinates u' v' hx' hy').mp (h x)
  have he := (coordinates v v' hy hy').mp (B.identity (F x))
  have hd := (coordinates u u' hx hx').mp (A.identity x)
  have e₁ := Chart.deriv_comp he hj hx hy
  have e₂ := Chart.deriv_comp hk hd hx hx'
  have eq := e₁.symm.trans e₂
  let det (L : H n →L[ℂ] H n) := (LinearMap.toMatrix' L.toLinearMap).det
  have de (L M : H n →L[ℂ] H n) : det (L.comp M) = det L * det M := by
    change (LinearMap.toMatrix' (L.toLinearMap.comp M.toLinearMap)).det = _
    rw [LinearMap.toMatrix'_comp,Matrix.det_mul]
  have t := congrArg det eq
  rw [de,de] at t
  exact t

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.jac_good
#print axioms KT3.CI.DP.Blow.jac_ne
#print axioms KT3.CI.DP.Blow.jac_change
