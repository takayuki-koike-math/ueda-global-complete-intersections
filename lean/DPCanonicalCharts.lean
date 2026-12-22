import DPCanonicalPanel
import ANNS.ChapterIII.BlowupDense

/-! # The determinant and the reduced exceptional equation in actual blow-up charts -/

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
open Tautological ProjectiveAtlas

variable {X : Type} [TopologicalSpace X] [T1Space X]
    {A : Atlas X} {p : X} (c : Center A p n)

def raw (i : Fin (n+1)) : OpenPartialHomeomorph c.space (H (n+1)) :=
  c.inner.trans (coord (basis n) (frame (basis n) i))

theorem raw_admitted (i : Fin (n+1)) : c.atlas.Admits ⟨n+1,raw c i⟩ :=
  Atlas.pull_chart c.inner (fun _ => c.inner_hol) (fun _ => c.inner_inv)
    (Tautological.admitted _ _)

theorem raw_cover (z : c.space) (hz : c.proj z ∈ c.e.source) :
    ∃ i, z ∈ (raw c i).source := by
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis n) (c.inner z).proj
  exact ⟨i,hz,hi⟩

theorem raw_locus (i : Fin (n+1)) {z : c.space} (hz : z ∈ (raw c i).source) :
    z ∈ c.divisor ↔ raw c i z (Fin.last n) = 0 := by
  rw [c.divisor_chart hz.1,Tautological.normal_zero (basis n)
    (e := frame (basis n) i) (z := c.inner z) hz.2]
  exact ⟨fun h => congrFun h 0,fun h => funext fun j =>
    (congrArg (Slice.last n 1 (raw c i z)) (Subsingleton.elim j 0)).trans h⟩

theorem raw_projection (i : Fin (n+1)) {w : H (n+1)}
    (hw : w ∈ (raw c i).target) :
    c.e (c.proj ((raw c i).symm w)) = panel i w := by
  rw [← c.chart_proj]
  exact congrArg (beta (basis n)) (c.inner.right_inv hw.2)

theorem raw_det (i : Fin (n+1)) {z : c.space} (hz : z ∈ (raw c i).source) :
    (Jacobian.hol (c.e ∘ c.proj ∘ (raw c i).symm) (raw c i z)).det =
      (-1 : ℂ) ^ (i.val + n) * raw c i z (Fin.last n) ^ n := by
  have he : c.e ∘ c.proj ∘ (raw c i).symm =ᶠ[𝓝 (raw c i z)] panel i :=
    ((raw c i).open_target.eventually_mem ((raw c i).map_source hz)).mono
      fun _ h => raw_projection c i h
  rw [Jacobian.det_hol,he.fderiv_eq,← Jacobian.det_hol,panel_det]

def outer (b : A.Pure (n+1)) (x : X) : OpenPartialHomeomorph c.space (H (n+1)) :=
  c.outer.trans (b.coord x)

theorem outer_admitted (b : A.Pure (n+1)) (x : X) :
    c.atlas.Admits ⟨n+1,outer c b x⟩ :=
  Atlas.pull_chart c.outer (fun _ => c.outside) (fun _ => c.lift_outside) (b.admitted x)

theorem outer_det (b : A.Pure (n+1)) (x : X) {z : c.space}
    (hz : z ∈ (outer c b x).source) :
    (Jacobian.hol (b.coord x ∘ c.proj ∘ (outer c b x).symm) (outer c b x z)).det = 1 := by
  have he : b.coord x ∘ c.proj ∘ (outer c b x).symm =ᶠ[𝓝 (outer c b x z)] id :=
    ((outer c b x).open_target.eventually_mem ((outer c b x).map_source hz)).mono
      fun _ h => (outer c b x).right_inv h
  rw [Jacobian.det_hol,he.fderiv_eq,← Jacobian.det_hol,Jacobian.hol_id,Matrix.det_one]

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.raw_admitted
#print axioms KT3.CI.DP.Blow.raw_cover
#print axioms KT3.CI.DP.Blow.raw_locus
#print axioms KT3.CI.DP.Blow.raw_det
#print axioms KT3.CI.DP.Blow.outer_admitted
#print axioms KT3.CI.DP.Blow.outer_det
