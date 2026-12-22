import DPCanonicalScale
import DPCanonicalFormula

/-! # The canonical class identity for the actual reduced exceptional line -/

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

open AnalyticGeometry.Adjunction HolBundle

def system : Coordinates c.atlas (fun _ => H 1) 1 where
  I := Idx n
  U := U c
  cover := cover c
  read i z := scale c i z • LinearMap.id
  write i z := (scale c i z)⁻¹ • LinearMap.id
  left i z h v := inv_smul_smul₀ (nonzero c i h) v
  right i z h v := smul_inv_smul₀ (nonzero c i h) v
  good i j z hi hj v := by
    apply ((ratio c i j hi hj).smul (good_const v)).congr
    exact Eventually.of_forall fun _ => mul_smul _ _ _

def divisorLine : HolBundle.Object c.atlas 1 := (system c).object

def taut (z : c.space) : (divisorLine c).V z :=
  (fun _ : Fin 1 => if z ∈ c.divisor then (0:ℂ) else 1)

theorem native (i : Idx n) {x : c.space} (hi : x ∈ U c i) (l : Fin 1) :
    (system c).read i x (taut c x) l = equation c i x := by
  change scale c i x * (if x ∈ c.divisor then (0:ℂ) else 1) = _
  by_cases h : x ∈ c.divisor
  · rw [ite_eq_left h,mul_zero]
    cases i with
    | none => exact False.elim (hi (show c.proj x = p from h))
    | some k => exact ((raw_locus c k hi).mp h).symm
  rw [ite_eq_right h,mul_one,eq_off c i h]

theorem component_eq (i : Idx n) {x : c.space} (hi : x ∈ U c i) :
    component (divisorLine c) (taut c) i x = equation c i x := by
  exact (congrFun ((system c).read_eq (i:=i) hi (taut c x)) 0).trans (native c i hi _)

def presentation : Exceptional c (divisorLine c) where
  s := taut c
  good x := by
    obtain ⟨i,hi⟩ := cover c x
    apply ((system c).good_iff (i:=i) hi).mpr
    apply good_pi.mpr
    intro l
    exact (good_equation c i hi).congr (((U c i).isOpen.eventually_mem hi).mono
      fun _ h => (native c i h l).symm)
  off x h i hi := by
    rw [component_eq c i hi,← eq_off c i h]
    exact nonzero c i hi
  simple x hx i hi := by
    change Idx n at i
    cases i with
    | none => exact False.elim (hi (show c.proj x = p from hx))
    | some k =>
      refine ⟨k,hi,fun _ => 1,good_const _,one_ne_zero,?_⟩
      filter_upwards [(U c (some k)).isOpen.eventually_mem hi] with y hy
      rw [one_mul,component_eq c _ hy]
      rfl

end Radial

open AnalyticGeometry

theorem canonical (b : A.Pure (n+1)) :
    Line.cl (Tangent.canonical (c.pure b)) =
      AnalyticGeometry.Intersection.restrictLine c.morphism (Line.cl (Tangent.canonical b)) +
        n • (show Picard.Classes c.atlas.object from Line.cl (Radial.divisorLine c)) :=
  canonical_class c b (Radial.presentation c)

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Radial.system
#print axioms KT3.CI.DP.Blow.Radial.presentation
#print axioms KT3.CI.DP.Blow.canonical
