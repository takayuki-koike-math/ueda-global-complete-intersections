import DPTProductRestrictMap
import DPKPHighBertini
import DPKPMember

/-! # §2.1. A smooth divisor in a base-point-free power of the polarization -/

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


open KT3.CI.DP.Hilbert.Graded

variable {T : Stage} {m n : ℕ}

theorem basefree_of_interpolates (h : Interpolates (Line.power T.L m)) :
    ∀ p : T.X, ∃ u : Rk T m, encode T m u p ≠ 0 := by
  intro p
  by_contra! hx
  apply interpolation_avoids_base (T := ⟨T.X,T.A,Line.power T.L m⟩) h p
  intro t
  obtain ⟨u,rfl⟩ := (secOf T m).surjective t
  exact (encode_zero_iff u p).mp (hx u)

variable [T2Space T.X] [CompactSpace T.X] [ConnectedSpace T.X] [SecondCountableTopology T.X]

private theorem free_regular (b : T.A.Pure n) (h : ∀ p : T.X, ¬ Bertini.Base T p) :
    ∃ t : sec T.L.sheaf ⊤, ∀ x, RegularAt b (fun _ : Fin 1 => t) x := by
  let m := Module.finrank ℂ (Global T.L)
  obtain ⟨s,hs⟩ := sections_of_finrank (T := T) (n := m) rfl
  have hc : Bertini.Complete s := hs
  have hn (x : T.X) : ¬ ∀ i, x ∈ Strict.zeroSet s i :=
    mt hc.base_iff.mpr (h x)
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

theorem aux_regular (b : T.A.Pure n)
    (h : ∀ p : T.X, ∃ u : Rk T m, encode T m u p ≠ 0) :
    ∃ t : sec (Line.power T.L m).sheaf ⊤, ∀ x, RegularAt
      (T := ⟨T.X,T.A,Line.power T.L m⟩) b (fun _ : Fin 1 => t) x := by
  apply free_regular (T := ⟨T.X,T.A,Line.power T.L m⟩) b
  intro p hp
  obtain ⟨u,hu⟩ := h p
  exact hu ((encode_zero_iff u p).mpr (hp (secOf T m u)))

theorem aux_cut (b : T.A.Pure (n+2)) (g : T.L.data.Metric) (hg : g.IsPositive) (hm : 0 < m)
    (h : ∀ p : T.X, ∃ u : Rk T m, encode T m u p ≠ 0) :
    ∃ S : Stage, ∃ _C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) (n+1),
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧ ConnectedSpace S.X := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨t,ht⟩ := aux_regular (T := T) b h
  obtain ⟨S,C,_,_,hS⟩ := regular_cut (T := ⟨T.X,T.A,Line.power T.L (k+1)⟩)
    b t ht _ (power_positive T.L g hg k)
  exact ⟨S,C,hS⟩

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.basefree_of_interpolates
#print axioms KT3.CI.DP.Hilbert.aux_regular
#print axioms KT3.CI.DP.Hilbert.aux_cut
