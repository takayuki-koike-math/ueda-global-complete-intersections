import IntrinsicNormalFrames
import AdjunctionVolumeChart
import ResiduePatch

/-! # The exact tangent sequence of an embedded smooth hypersurface -/
namespace KT3.IntrinsicNormal
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation
open ANNS.ChapterIII.ComplexTangent AnalyticGeometry.Adjunction
open KT3.IdealSequence KT3.SerreRestriction KT3.LaurentFamily
open scoped Topology Classical Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))

local notation "J" => charts hi bx by'
local notation "B" => idealBundle hi bx by'
local notation "L" => divisor hi bx by'
local notation "D" => differential hi bx by'

local notation "T" => inclusionMap bx by' i.val.base
variable (y : Y)

theorem onto : Surjective (D y) := by
  let x : X := i.val.base y
  let j := idx hi bx by' x
  apply surjective_of_ne_zero_of_finrank_eq_one ((L).data.rank x)
  intro hz
  apply IdealSequence.grad_ne hi bx by' y (mem hi bx by' x) (generator hi bx by' j)
  apply ContinuousLinearMap.ext
  intro w
  have h := read_idx hi bx by' y ((TA bx).data.write x x w)
  dsimp only at h
  rw [hz,LinearMap.zero_apply,map_zero,(TA bx).data.read_write (i:=x) (bx.mem x)] at h
  exact h.symm

theorem vanishes (v : (TA by').V y) : D y (T y v) = 0 := by
  let x : X := i.val.base y
  let j := idx hi bx by' x
  let a := generator hi bx by' j
  have h := mem hi bx by' x
  have f := (ResidueStalks.immersion hi).regular
  have he := Volume.annihilate bx by' f (by'.mem y) (bx.mem x)
    (Atlas.extend_good (eqn a) h) (zero_eventually y h a) ((TA by').data.read y y v)
  rw [← inclusion_coord bx by' i.val.base f (by'.mem y) (bx.mem x)] at he
  change grad bx x (Atlas.extend (eqn a)) x ((TA bx).data.read x x (T y v)) •
    (L).data.write j x (Pi.single 0 1) = 0
  rw [he,zero_smul]

theorem kernel_eq :
    LinearMap.range (T y) = LinearMap.ker (D y) := by
  let _ := (TA bx).data.finiteDimensional (i.val.base y)
  let _ := (TA by').data.finiteDimensional y
  let _ := (L).data.finiteDimensional (i.val.base y)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    exact vanishes hi bx by' y v
  rw [LinearMap.finrank_range_of_inj
    (AnalyticGeometry.Adjunction.inclusion_injective bx by' i.val.base (ResidueStalks.immersion hi) y), (TA by').data.rank]
  have he := (D y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto hi bx by' y),finrank_top,(L).data.rank,
    (TA bx).data.rank] at he
  omega

theorem exact_fiber :
    Injective (T y) ∧ Function.Exact (T y) (D y) ∧ Surjective (D y) := by
  refine ⟨AnalyticGeometry.Adjunction.inclusion_injective bx by' i.val.base (ResidueStalks.immersion hi) y,?_,
    onto hi bx by' y⟩
  intro v
  change v ∈ LinearMap.ker (D y) ↔ v ∈ LinearMap.range (T y)
  rw [kernel_eq hi]

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.onto
#print axioms KT3.IntrinsicNormal.vanishes
#print axioms KT3.IntrinsicNormal.kernel_eq
#print axioms KT3.IntrinsicNormal.exact_fiber
