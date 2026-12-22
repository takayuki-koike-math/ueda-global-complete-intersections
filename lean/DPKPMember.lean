import DPBertiniComplete
import DPConnectCut

/-! # §2.1. A smooth fundamental divisor from regularity along the base -/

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

namespace KT3.CI.DP.Down.Bertini
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent

variable {T : Stage} {n : ℕ}

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]

/-- A single member regular along the whole base locus suffices.
The coefficients keeping this property form a nonempty open set.
Away from the base locus the regular coefficients form a residual set. -/
theorem regular_member (b : T.A.Pure (n+2)) (s : Fin (n+2) → sec T.L.sheaf ⊤)
    (hc : Complete s)
    (h : ∃ t : sec T.L.sheaf ⊤, ∀ p, Base T p → RegularAt b (fun _ : Fin 1 => t) p) :
    ∃ t : sec T.L.sheaf ⊤, ∀ p, RegularAt b (fun _ : Fin 1 => t) p := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨c,hc',_⟩ := hc t
  let K := ⋂ i, Strict.zeroSet s i
  have hk : IsCompact K := (isClosed_iInter (Strict.zero_closed s)).isCompact
  have hA : (fun _ : Fin 1 => c) ∈ goodOn b s 1 K := by
    have e : combine s (fun _ : Fin 1 => c) = fun _ : Fin 1 => t := funext fun _ => hc'.symm
    intro p hp
    rw [e]
    exact ht p (hc.base_iff.mpr (mem_iInter.mp hp))
  have hd := dense_of_mem_residual (isMeagre_iUnion (fun i => exceptional b s 1 i))
  obtain ⟨A,hK,ha⟩ := mem_closure_iff.mp (hd _) _ (open_goodOn b s 1 hk) hA
  refine ⟨combine s A 0,fun p => ?_⟩
  have e : (fun _ : Fin 1 => combine s A 0) = combine s A :=
    funext fun i => congrArg (combine s A) (Subsingleton.elim 0 i)
  rw [e]
  by_cases hp : p ∈ K
  · exact hK p hp
  obtain ⟨i,hi⟩ := not_forall.mp (mt mem_iInter.mpr hp)
  have hg : A ∈ goodOn b s 1 (Strict.zeroSet s i)ᶜ :=
    Classical.byContradiction fun hn => ha (mem_iUnion.mpr ⟨i,hn⟩)
  exact hg p hi

variable [ConnectedSpace T.X]

/-- Realize the selected member as a connected divisor with the restricted polarization. -/
theorem regular_cut (b : T.A.Pure (n+2)) (t : sec T.L.sheaf ⊤)
    (ht : ∀ p, RegularAt b (fun _ : Fin 1 => t) p) (g : T.L.data.Metric)
    (hg : g.IsPositive) :
    ∃ S : Stage, ∃ C : Cut S T (n+1), C.definingSection = t ∧ C.large = b ∧
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧ ConnectedSpace S.X := by
  let s := fun _ : Fin 1 => t
  let Z := Strict.zeroSet s 0
  have hZ {W : Opens T.X} (a : Frame T.L.sheaf W) {y : T.X} (hy : y ∈ W) :
      y ∈ Z ↔ components s a y = 0 := by
    rw [show Z = Strict.zeroSet s 0 from rfl,Strict.zero_iff s a hy]
    exact ⟨fun e => funext fun j => (congrArg (components s a y)
      (Subsingleton.elim j 0)).trans e,fun e => congrFun e 0⟩
  have hj (p : Z) : ∃ (W : Opens T.X) (a : Frame T.L.sheaf W),
      p.val ∈ W ∧ components s a p.val = 0 ∧
      Function.Surjective (fderiv ℂ (components s a ∘ (b.coord p.val).symm)
        (b.coord p.val p.val)) := by
    obtain ⟨W,a,hw,ha⟩ := ht p.val
    have e := (hZ a hw).mp p.property
    exact ⟨W,a,hw,e,ha e⟩
  obtain ⟨H,hb⟩ := slice_submanifold (r := 1) (n := n+1) (S := Z) b rfl
    (Strict.zero_closed s 0) (by
      intro p
      obtain ⟨W,a,hw,_,hd⟩ := hj p
      refine ⟨components s a,components_good s a hw,?_,hd⟩
      filter_upwards [W.isOpen.eventually_mem hw] with y hy
      exact hZ a hy)
  let S : Stage := ⟨TopCat.of Z,H.atlas,T.L.data.pullObject H.inclusion⟩
  let C : Cut S T (n+1) := by
    refine ⟨H.inclusionMap,H.presentation,inferInstance,inferInstance,hb,b,t,hj,?_,
      Adjunction.pull_class T.L H.inclusion⟩
    intro x W a hw he
    exact ⟨⟨x,(hZ a hw).mpr he⟩,rfl⟩
  exact ⟨S,C,rfl,rfl,inferInstanceAs (T2Space Z),isCompact_iff_compactSpace.mp H.closed.isCompact,
    inferInstanceAs (SecondCountableTopology Z),C.connected g hg⟩

theorem member_cut (b : T.A.Pure (n+2)) (s : Fin (n+2) → sec T.L.sheaf ⊤)
    (hc : Complete s)
    (h : ∃ t : sec T.L.sheaf ⊤, ∀ p, Base T p → RegularAt b (fun _ : Fin 1 => t) p)
    (g : T.L.data.Metric) (hg : g.IsPositive) :
    ∃ S : Stage, ∃ _C : Cut S T (n+1),
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧ ConnectedSpace S.X := by
  obtain ⟨t,ht⟩ := regular_member b s hc h
  obtain ⟨S,C,_,_,hS⟩ := regular_cut b t ht g hg
  exact ⟨S,C,hS⟩

end
end KT3.CI.DP.Down.Bertini

#print axioms KT3.CI.DP.Down.Bertini.regular_member
#print axioms KT3.CI.DP.Down.Bertini.regular_cut
#print axioms KT3.CI.DP.Down.Bertini.member_cut
