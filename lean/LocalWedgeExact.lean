import LocalDbarMatrix
import ANNS.ChapterIII.MixedWedgeSymbol
import ANNS.ChapterIII.HighestDegreeSlots
import ANNS.ChapterIII.TypedPairStar
import Mathlib.Algebra.Exact.Basic

/-! # Exactness of the two exterior symbols in arbitrary slot enumerations

A single nonzero coordinate gives the contracting homotopy by antiholomorphic
insertion. We use the ANNS anticommutation relation on the exterior algebra
and its bidegree statement before returning to the real-chart system.
-/

open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open scoped ContDiff Classical Topology
open Complex Filter Set

noncomputable section
namespace KT3.LocalDbar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536


open HolBundle HolBundle.Presentation Hodge.DisplayProbe
open Bidegree Bidegree.FiberHodge Positivity


variable {m s a b t u r : ℕ}

theorem symbol_mul (w : H m) (v : Alg m) :
    symbolPlus .anti w v = gen .anti w * v := by
  rw [symbolPlus_apply,gen_sum,Finset.sum_mul]
  simp only [smul_mul_assoc]

theorem symbol_degree (w : H m) {v : Alg m} (hv : ofType a b v) :
    ofType a (b+1) (symbolPlus .anti w v) := by
  have hw : ofType 0 1 (gen .anti w) := by
    unfold ofType
    simpa only [word_zero,one_mul,word_succ,mul_one] using
      pure_mem (1 : ℂ) (0 : Fin 0 → H m) (Fin.cons w (0 : Fin 0 → H m))
  rw [symbol_mul]
  simpa only [Nat.zero_add,Nat.add_comm 1 b] using product_type hw hv

theorem symbol_twice (w : H m) (v : Alg m) :
    symbolPlus .anti w (symbolPlus .anti w v) = 0 := by
  have hw : gen .anti w * gen .anti w = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [symbol_mul,symbol_mul,← mul_assoc,hw,zero_mul]

theorem vector_degree (c : Slot m s a b → ℂ) (j : Fin s) : ofType a b (vector c j) := by
  rw [vector,Finset.sum_apply]
  apply Finset.sum_induction _ _ (fun _ _ => type_add) type_zero
  intro i _
  apply type_smul
  rw [Hodge.DisplayProbe.unit,Pi.single_apply]
  split
  · exact pure_mem _ _ _
  · exact type_zero

variable (σ : Slot m s a b ≃ Fin t) (τ : Slot m s a (b+1) ≃ Fin u)
    (ρ : Slot m s a (b+1+1) ≃ Fin r)

def action (w : H m) (v : Fiber t) : Fiber u := ∑ k, w k • mult σ τ k v

theorem action_vector (w : H m) (v : Fiber t) :
    vector (action σ τ w v ∘ τ) =
      fun i => symbolPlus .anti w (vector (v ∘ σ) i) := by
  let f := fun i => symbolPlus .anti w (vector (v ∘ σ) i)
  have he : action σ τ w v ∘ τ =
      fun k : Slot m s a (b+1) => coord k f := by
    funext k
    change (∑ j, w j • mult σ τ j v) (τ k) =
      entry k (symbolPlus .anti w (vector (v ∘ σ) k.1))
    rw [symbolPlus_apply,Finset.sum_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change w i • afterLetter (entry (τ.symm (τ k))) .anti i
      (vector (v ∘ σ) (τ.symm (τ k)).1) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [he]
  exact expand fun i => symbol_degree w (vector_degree _ i)

theorem vector_inj : Function.Injective (fun v : Fiber t => vector (v ∘ σ)) := by
  intro v w h
  funext i
  obtain ⟨k,rfl⟩ := σ.surjective i
  exact (coord_vector (v ∘ σ) k).symm.trans
    ((congrArg (coord k) h).trans (coord_vector (w ∘ σ) k))

theorem vector_zero : vector ((0 : Fiber t) ∘ σ) = 0 := by
  simp [vector]

theorem action_exact (w : H m) (hw : w ≠ 0) :
    Function.Exact (action σ τ w) (action τ ρ w) := by
  intro v
  constructor
  · intro hv
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hw
    change w k ≠ 0 at hk
    let z := vector (v ∘ τ)
    have hz (i) : symbolPlus .anti w (z i) = 0 := by
      have e := action_vector τ ρ w v
      rw [hv,vector_zero] at e
      exact congrFun e.symm i
    let f := fun i => (w k)⁻¹ • ca k (z i)
    have hf (i) : ofType a b (f i) := type_smul _ (ca_type k (vector_degree _ i))
    let c : Fiber t := fun i => coord (σ.symm i) f
    have he : vector (c ∘ σ) = f := by
      simp only [c,Function.comp_def,Equiv.symm_apply_apply]
      exact expand hf
    refine ⟨c,vector_inj τ ?_⟩
    dsimp only
    rw [action_vector,he]
    funext i
    have hi := insert_symbol .anti w k (z i)
    rw [hz,map_zero] at hi
    change symbolPlus .anti w ((w k)⁻¹ • ca k (z i)) = z i
    have hc : symbolPlus .anti w (ca k (z i)) = w k • z i := (sub_eq_zero.mp hi.symm).symm
    rw [map_smul,hc,inv_smul_smul₀ hk]
  · rintro ⟨u,rfl⟩
    apply vector_inj ρ
    dsimp only
    rw [action_vector,action_vector,vector_zero]
    funext i
    exact symbol_twice _ _

end KT3.LocalDbar
end

#print axioms KT3.LocalDbar.action_vector
#print axioms KT3.LocalDbar.action_exact
