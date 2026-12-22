import DPKahlerPatch

/-! # A Kähler metric on the ANNS blow-up of a point of a Kähler manifold

On the punctured coordinate patch we add the complex Hessian of a small
multiple of the cutoff logarithm of the Euclidean square. In the affine
blow-up charts the singular logarithm of the fiber variable drops out.
The remaining smooth form is positive by the joint immersion of the
blow-down and direction maps near the exceptional set, and by the
uniform perturbation bound on the compact collar. The construction
agrees with the original metric outside a compact neighborhood.
-/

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
variable [T2Space X] (c : Center A p n) {b : A.Pure (n+1)}
    (g : Fundamental.Metric b) (hg : g.Kahler) {a t : ℝ}

def outerModel (hg : g.Kahler) (t : ℝ) (ha : 0 < a) (hd : disk n a ⊆ c.e.target)
    (x : X) {z : H (n+1)} (hz : z ∈ (outer c b x).target)
    (hf : far c a (c.proj ((outer c b x).symm z))) :
    Model (c.pure b) c.divisorᶜ (reference c g a t) (outer c b x) z where
  field := b.matrixIn g.val (b.coord x)
  pos := g.in_frame (b.admitted x) hz.1
  closed := by
    have h' := (g.closed_iff (b.admitted x) ((b.coord x).map_target hz.1)).mp (hg _)
    rwa [(b.coord x).right_inv hz.1] at h'
  near := by
    let d := outer c b x
    have h := (d.symm.continuousAt hz).eventually
      ((c.regular _).1.eventually ((far_open c ha hd).eventually_mem hf))
    filter_upwards [d.open_target.eventually_mem hz,h] with w hw h'
    exact ⟨g.property.2 _ (b.admitted x) _ hw.1,
      fun _ => (outside c g a t x hw ha h').symm⟩

include hg in
theorem patch_cover (ha : 0 < a) (hd : disk n a ⊆ c.e.target) (ht : 0 < t)
    (h : Stable c g a t) :
    Presented (c.pure b) c.divisorᶜ (reference c g a t) := by
  intro y
  by_cases hy : c.proj y ∈ c.e.source
  · obtain ⟨i,hi⟩ := raw_cover c y hy
    exact ⟨raw c i,raw_admitted c i,hi,⟨innerModel c g i hg ht h ((raw c i).map_source hi)⟩⟩
  have hn : c.proj y ≠ p := fun e => hy (e.symm ▸ c.mem)
  let d := outer c b (c.proj y)
  have hm : y ∈ d.source := ⟨hn,b.mem _⟩
  refine ⟨d,outer_admitted c b _,hm,⟨outerModel c g hg t ha hd _ (d.map_source hm) ?_⟩⟩
  change far c a (c.proj (d.symm (d y)))
  rw [d.left_inv hm]
  exact fun e => (hy e).elim

include hg in
theorem patched :
    ∃ a t : ℝ, 0 < a ∧ 0 < t ∧ disk n a ⊆ c.e.target ∧
      ∃ g' : Fundamental.Metric (c.pure b), g'.Kahler ∧
        ∀ x ∈ c.divisorᶜ, g'.val x = reference c g a t x := by
  obtain ⟨a,ha,hd⟩ := radius c
  obtain ⟨t,ht,h⟩ := stable_scale c g ha hd
  exact ⟨a,t,ha,ht,hd,extend c.dense (patch_cover c g hg ha hd ht h)⟩

end Kahler

/-- Blowing up a point preserves Kählerness. The ambient dimension is n + 1. -/
theorem point_kahler {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X} {p : X}
    (c : Center A p n) {b : A.Pure (n+1)} (g : Fundamental.Metric b) (hg : g.Kahler) :
    ∃ g' : Fundamental.Metric (c.pure b), g'.Kahler := by
  obtain ⟨_,_,_,_,_,g',hg',_⟩ := Kahler.patched c g hg
  exact ⟨g',hg'⟩

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.outerModel
#print axioms KT3.CI.DP.Blow.Kahler.patch_cover
#print axioms KT3.CI.DP.Blow.Kahler.patched
#print axioms KT3.CI.DP.Blow.point_kahler
