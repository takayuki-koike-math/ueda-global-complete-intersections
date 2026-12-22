import DPCanonical
import DPStrictOrder

/-! # Agreement of the exceptional line with the equations of the strict transforms -/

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
open Atlas HolBundle ANNS.Projective ProjectiveAtlas Tautological
open scoped LinearAlgebra.Projectivization
variable {X : TopCat.{0}} [T1Space X] {A : Atlas X} {p : X}
  (c : Center A p n)
namespace Radial

open AnalyticGeometry.Adjunction

theorem zero_iff (x : c.space) :
    taut c x = 0 ↔ c.proj x = p := by
  change (fun _ : Fin 1 => if x ∈ c.divisor then (0:ℂ) else 1) = (0 : H 1) ↔ x ∈ c.divisor
  by_cases hx : x ∈ c.divisor
  · exact ⟨fun _ => hx,fun _ => funext fun _ => ite_eq_left hx⟩
  refine ⟨fun h => ?_,fun h => (hx h).elim⟩
  have e : (if x ∈ c.divisor then (0:ℂ) else 1) = 0 := congrFun h 0
  rw [ite_eq_right hx] at e
  exact (one_ne_zero e).elim

theorem in_pivot (k : Fin (n+1)) {x : c.space} (h : x ∈ U c (some k)) :
    component (divisorLine c) (taut c) (some k) x = Strict.exceptionalEq c (pivot k) x :=
  (component_eq c _ h).trans (coord_eq c k x)

theorem in_frame (f : ProjectiveAtlas.Frame (H (n+1)) n)
    (k : Fin (n+1)) {z : c.space} (hk : z ∈ U c (some k))
    (hf : z ∈ (Strict.patch c f).source) :
    c.atlas.Good (Strict.changeFactor c f (pivot k)) z ∧
    Strict.changeFactor c f (pivot k) z ≠ 0 ∧
    ∀ᶠ x in 𝓝 z, Strict.exceptionalEq c f x = Strict.changeFactor c f (pivot k) x *
      component (divisorLine c) (taut c) (some k) x := by
  refine ⟨Strict.change_good c f (pivot k) hk,Strict.change_ne c f (pivot k) hf hk,?_⟩
  filter_upwards [(U c (some k)).isOpen.eventually_mem hk] with x hx
  rw [in_pivot c k hx]
  exact Strict.change_exceptional c f (pivot k) hx

theorem pull (e : ProjectiveAtlas.Frame (H (n+1)) n)
    {w : X → H n} (he : Strict.Adapted c e w)
    (k : Fin (n+1)) {x : c.space} (hx : x ∈ U c (some k)) :
    w (c.proj x) = component (divisorLine c) (taut c) (some k) x •
      Strict.equations c e (pivot k) x := by
  rw [in_pivot c k hx]
  exact Strict.pull_equations c e (pivot k) he hx

end Radial
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Radial.zero_iff
#print axioms KT3.CI.DP.Blow.Radial.in_pivot
#print axioms KT3.CI.DP.Blow.Radial.in_frame
#print axioms KT3.CI.DP.Blow.Radial.pull
