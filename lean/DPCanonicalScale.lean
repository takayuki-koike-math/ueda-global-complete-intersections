import DPCanonicalCharts
import ANNS.ChapterIII.BlowupIncidence

/-! # Native line frames for the reduced exceptional divisor -/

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
abbrev Idx (n : ℕ) := Option (Fin (n+1))

def U : Idx n → Opens c.space
  | none => c.offCenter
  | some k => ⟨(raw c k).source,(raw c k).open_source⟩

theorem cover (x : c.space) : ∃ i, x ∈ U c i := by
  by_cases h : c.proj x = p
  · obtain ⟨k,hk⟩ := raw_cover c x (h.symm ▸ c.mem)
    exact ⟨some k,hk⟩
  exact ⟨none,h⟩

def pivot (k : Fin (n+1)) := frame (basis n) k

theorem has_vector (z : c.space) : ∃ v : Fiber (c.direction z), v ≠ 0 := by
  obtain ⟨k,hk⟩ := ProjectiveAtlas.cover (basis n) (c.direction z)
  exact ⟨generator (pivot k) _,generator_ne (pivot k) hk⟩

def vector (z : c.space) : Fiber (c.direction z) :=
  if z ∈ c.divisor then (has_vector c z).choose else ⟨_,c.mem_direction z⟩

def scale : Idx n → c.space → ℂ
  | none => fun _ => 1
  | some k => fun z => lead (pivot k) (vector c z).val

def equation : Idx n → c.space → ℂ
  | none => fun _ => 1
  | some k => fun z => raw c k z (Fin.last n)

theorem coord_eq (k : Fin (n+1)) (x : c.space) :
    equation c (some k) x = lead (pivot k) (c.e (c.proj x)) := by
  rw [← c.chart_proj]
  exact congrFun (normal_coordinate (basis n) (pivot k) (c.inner x)) 0

theorem eq_off (i : Idx n) {x : c.space} (hx : x ∉ c.divisor) :
    scale c i x = equation c i x := by
  cases i with
  | none => rfl
  | some k =>
    change lead (pivot k) (vector c x).val = _
    unfold vector
    rw [ite_eq_right hx,coord_eq]

theorem nonzero (i : Idx n) {x : c.space} (hi : x ∈ U c i) :
    scale c i x ≠ 0 := by
  cases i with
  | none => exact one_ne_zero
  | some k =>
    by_cases h : x ∈ c.divisor
    · intro he
      have ht := expand (pivot k) (p:=c.direction x) hi.2 (vector c x)
      change lead (pivot k) (vector c x).val = 0 at he
      rw [he,zero_smul] at ht
      unfold vector at ht
      rw [ite_eq_left h] at ht
      exact (has_vector c x).choose_spec ht.symm
    rw [eq_off c _ h]
    exact mt (raw_locus c k hi).mpr h

theorem good_equation (i : Idx n) {x : c.space} (hi : x ∈ U c i) :
    c.atlas.Good (equation c i) x := by
  cases i with
  | none => exact good_const _
  | some k => exact good_pi.mp (good_chart (raw_admitted c k) hi) (Fin.last n)

theorem ratio (i j : Idx n) {x : c.space} (hi : x ∈ U c i) (hj : x ∈ U c j) :
    c.atlas.Good (fun y => scale c j y * (scale c i y)⁻¹) x := by
  by_cases h : x ∈ c.divisor
  · cases i with
    | none => exact False.elim (hi (show c.proj x = p from h))
    | some i =>
      cases j with
      | none => exact False.elim (hj (show c.proj x = p from h))
      | some j =>
        have hg := ((good_normalized (basis n) (pivot i) (p:=c.direction x) hi.2).comp
          (F:=c.direction) (c.direction_regular hi.1)).postcomp ((lead (pivot j)).analyticAt _)
        apply hg.congr
        filter_upwards [(U c (some i)).isOpen.eventually_mem hi] with y hy
        have ht := expand (pivot i) (p:=c.direction y) hy.2 (vector c y)
        have e := congrArg (fun v : Fiber (c.direction y) => lead (pivot j) v.val) ht
        change lead (pivot j) (scale c (some i) y • normalized (lead (pivot i)) (c.direction y)) =
          scale c (some j) y at e
        rw [map_smul,smul_eq_mul] at e
        rw [← e,mul_comm,inv_mul_cancel_left₀ (nonzero c _ hy)]
        rfl
  have gh (k : Idx n) (hk : x ∈ U c k) : c.atlas.Good (scale c k) x := by
    apply (good_equation c k hk).congr
    filter_upwards [c.offCenter.isOpen.eventually_mem (show x ∈ c.offCenter from h)] with y hy
    exact (eq_off c k hy).symm
  exact AnalyticAt.mul (gh j hj) (c.atlas.functions.inv (gh i hi) (nonzero c i hi))

end Radial
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Radial.nonzero
#print axioms KT3.CI.DP.Blow.Radial.good_equation
#print axioms KT3.CI.DP.Blow.Radial.ratio
