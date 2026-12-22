import DPBertiniComplete
import DPLiftCurveNative

/-! # §2.2. A transverse divisor from Kodaira interpolation -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Down KT3.CI.DP.Down.Bertini

variable {T : Stage} {n : ℕ}

theorem interpolation_avoids_base (h : Interpolates T.L) (x : T.X) :
    ¬ Bertini.Base T x := by
  obtain ⟨j,hj⟩ := T.L.data.cover x
  let e := T.L.data.localFrame j
  obtain ⟨t,ht⟩ := value_surj h e hj 1
  intro hb
  have hz := hb t _ (Strict.sheafFrame T.L j) hj
  let z : T.L.data.U j := ⟨x,hj⟩
  have he : components (fun _ : Fin 1 => t) (Strict.sheafFrame T.L j) x 0 =
      KodairaEmbedding.value T.L e hj t :=
    components_val (fun _ : Fin 1 => t) (Strict.sheafFrame T.L j) le_rfl z 0
  exact zero_ne_one (hz.symm.trans (he.trans ht))

variable [T2Space T.X] [CompactSpace T.X] [ConnectedSpace T.X] [SecondCountableTopology T.X]

theorem interpolating_regular (b : T.A.Pure (n+2)) (h : Interpolates T.L) :
    ∃ t : sec T.L.sheaf ⊤, ∀ x, RegularAt b (fun _ : Fin 1 => t) x := by
  let m := Module.finrank ℂ (Global T.L)
  obtain ⟨s,hs⟩ := sections_of_finrank (T := T) (n := m) rfl
  have hc : Bertini.Complete s := hs
  have hn (x : T.X) : ¬ ∀ i, x ∈ Strict.zeroSet s i :=
    mt hc.base_iff.mpr (interpolation_avoids_base h x)
  have ht : TransverseBase b s := fun y hy => False.elim (hn y hy)
  obtain ⟨i,_⟩ := not_forall.mp (hn (Classical.arbitrary T.X))
  let C : Fin 1 → H m := fun _ j => if j = i then 1 else 0
  have hC : RowRank C := by
    intro y
    refine ⟨fun _ => y 0,?_⟩
    funext l
    rw [Subsingleton.elim l 0]
    simp [applyMatrix_apply,C,ite_mul]
  obtain ⟨A,hA⟩ := (dense_goodOn b s ht hC).nonempty
  have he : (fun _ : Fin 1 => combine s A 0) = combine s A :=
    funext fun j => congrArg (combine s A) (Subsingleton.elim 0 j)
  exact ⟨combine s A 0,fun x => he.symm ▸ (show RegularAt b (combine s A) x from hA x (mem_univ x))⟩

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.interpolation_avoids_base
#print axioms KT3.CI.DP.Hilbert.interpolating_regular
