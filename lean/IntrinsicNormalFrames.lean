import EmbeddingEstimate
import ExteriorPairedFrames
import ANNS.ChapterIII.AdjunctionNormal
import ANNS.ChapterIII.LineBundleOperations

/-! # Reading the derivative of an ideal generator in the actual dual ideal line -/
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

abbrev divisor := Line.dual (idealLine hi bx by')
abbrev charts := RankDescent.Frames.ofRank (rank_one hi bx by')

def generator (j : (charts hi bx by').I) :
    Descent.Frame (sheaf i) ((charts hi bx by').U j) :=
  ((charts hi bx by').e j).lineFrame

local notation "J" => charts hi bx by'
local notation "B" => idealBundle hi bx by'
local notation "L" => divisor hi bx by'

theorem basis_read (j : (J).I) {x : X} (hx : x ∈ (J).U j) :
    (B).data.read j x (idealValue hi bx by' (generator hi bx by' j) hx) 0 = 1 := by
  let r := generator hi bx by' j
  have h := congrFun (Gluing.recover_read (A := AX) J j le_rfl (vec r le_rfl 1) ⟨x,hx⟩) 0
  refine h.trans ?_
  change GeometricDescent.atPoint AX.functions (U := (J).U j) ⟨x,hx⟩
    (val r le_rfl (vec r le_rfl 1)) = 1
  rw [val_vec,map_one]

theorem eval_generator (j : (J).I) {x : X} (hx : x ∈ (J).U j)
    (u : Module.Dual ℂ ((B).V x)) :
    u (idealValue hi bx by' (generator hi bx by' j) hx) = (L).data.read j x u 0 := by
  have h := HolBundle.Presentation.Dual.pairing (B).data (i := j) hx u
    (idealValue hi bx by' (generator hi bx by' j) hx)
  rw [dotProduct,Fin.sum_univ_one,basis_read hi bx by' j hx,mul_one] at h
  exact h.symm

def idx (x : X) := ((J).around x).choose

theorem mem (x : X) : x ∈ (J).U (idx hi bx by' x) := ((J).around x).choose_spec

def differential (y : Y) : (TA bx).V (i.val.base y) →ₗ[ℂ] (L).V (i.val.base y) :=
  let x : X := i.val.base y
  let j := idx hi bx by' x
  let g := Atlas.extend (eqn (generator hi bx by' j))
  ((grad bx x g x).toLinearMap.comp ((TA bx).data.read x x)).smulRight
    ((L).data.write j x (Pi.single 0 1))

theorem read_idx (y : Y) (v : (TA bx).V (i.val.base y)) :
    let x : X := i.val.base y
    let j := idx hi bx by' x
    (L).data.read j x (differential hi bx by' y v) 0 =
      grad bx x (Atlas.extend (eqn (generator hi bx by' j))) x ((TA bx).data.read x x v) := by
  let x : X := i.val.base y
  let j := idx hi bx by' x
  let g := Atlas.extend (eqn (generator hi bx by' j))
  change (L).data.read j x (grad bx x g x ((TA bx).data.read x x v) •
    (L).data.write j x (Pi.single 0 1)) 0 = _
  rw [map_smul,(L).data.read_write (i:=j) (mem hi bx by' x),Pi.smul_apply,
    Pi.single_eq_same,smul_eq_mul,mul_one]

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.basis_read
#print axioms KT3.IntrinsicNormal.eval_generator
#print axioms KT3.IntrinsicNormal.read_idx
