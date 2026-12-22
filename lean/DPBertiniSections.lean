import DPLowerJacobian
import SliceLocusDirections

/-! # Linear combinations of sections in any local frame -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
namespace Bertini

variable {T : Stage} {n m r N : ℕ} {x : T.X} {U : Opens T.X}


def combine (s : Fin n → sec T.L.sheaf ⊤) (A : Fin m → H n) (i : Fin m) :
    sec T.L.sheaf ⊤ := ∑ k, T.A.object.scalar (A i k) • s k

def coordValue (a : Frame T.L.sheaf U) (z : U) : sec T.L.sheaf ⊤ →+ ℂ where
  toFun t := T.A.object.value z (val a le_rfl (resM le_top t))
  map_zero' := by
    have h : resM (M := T.L.sheaf) (show U ≤ ⊤ from le_top) (0 : sec T.L.sheaf ⊤) = 0 := by
      have e := res_add (M := T.L.sheaf) (show U ≤ ⊤ from le_top) 0 0
      rw [zero_add] at e
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [h,map_zero,map_zero]
  map_add' u v := by rw [res_add,map_add,map_add]

theorem coordValue_scalar (a : Frame T.L.sheaf U) (z : U) (c : ℂ)
    (t : sec T.L.sheaf ⊤) :
    coordValue a z (T.A.object.scalar c • t) = c * coordValue a z t := by
  change T.A.object.value z (val a le_rfl (resM le_top (T.A.object.scalar c • t))) = _
  rw [res_smul,map_smul,smul_eq_mul,map_mul]
  exact congrArg (fun w => w * coordValue a z t) (T.A.object.value_const z c)

theorem combination (s : Fin n → sec T.L.sheaf ⊤) (A : Fin m → H n)
    (a : Frame T.L.sheaf U) (hx : x ∈ U) (i : Fin m) :
    components (combine s A) a x i = ∑ k, A i k * components s a x k := by
  let z : U := ⟨x,hx⟩
  rw [components_val (combine s A) a le_rfl z i]
  change coordValue a z (∑ k, T.A.object.scalar (A i k) • s k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coordValue_scalar,components_val s a le_rfl z k]
  rfl

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.coordValue_scalar
#print axioms KT3.CI.DP.Down.Bertini.combination
