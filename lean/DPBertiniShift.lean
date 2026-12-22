import DPBertiniSections

/-! # Perturb a tuple by multiples of a member nonzero on a given open set -/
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


def RegularAt (b : T.A.Pure N) (t : Fin m → sec T.L.sheaf ⊤) (x : T.X) : Prop :=
  ∃ (W : Opens T.X) (a : Frame T.L.sheaf W), x ∈ W ∧
    (components t a x = 0 → Function.Surjective
      (fderiv ℂ (components t a ∘ (b.coord x).symm) (b.coord x x)))

def shift (A : Fin m → H n) (k : Fin n) (v : H m) : Fin m → H n :=
  fun i j => A i j - if j = k then v i else 0

theorem shift_zero (A : Fin m → H n) (k : Fin n) : shift A k 0 = A := by
  ext i j
  simp [shift]

theorem continuous_shift (A : Fin m → H n) (k : Fin n) : Continuous (shift A k) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : j = k <;> simp only [shift,h,ite_true,ite_false] <;> fun_prop

variable (s : Fin n → sec T.L.sheaf ⊤) (A : Fin m → H n) (k : Fin n) (v : H m)
def augmented : Fin (m+1) → sec T.L.sheaf ⊤ := Fin.cons (s k) (combine s A)

theorem augmented_first (a : Frame T.L.sheaf U) (x : T.X) :
    components (augmented s A k) a x 0 = components s a x k := by
  simp only [components,augmented,Fin.cons_zero]

theorem shifted (a : Frame T.L.sheaf U) (hx : x ∈ U) :
    components (combine s (shift A k v)) a x = constraints (augmented s A k) v a x := by
  funext i
  change _ = components (augmented s A k) a x i.succ - v i * components (augmented s A k) a x 0
  have hs : components (augmented s A k) a x i.succ = components (combine s A) a x i := by
    simp only [components,augmented,Fin.cons_succ]
  rw [hs,augmented_first,combination _ _ _ hx,combination _ _ _ hx]
  simp only [shift,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.shift_zero
#print axioms KT3.CI.DP.Down.Bertini.continuous_shift
#print axioms KT3.CI.DP.Down.Bertini.augmented_first
#print axioms KT3.CI.DP.Down.Bertini.shifted
