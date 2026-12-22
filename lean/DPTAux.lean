import DPTAuxRegular

/-! # §2.1. The reduced auxiliary divisor on a curve and a disjoint second section -/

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

variable {T : Stage} {m : ℕ}

private theorem avoid_points (h : ∀ p : T.X, ∃ u : Rk T m, encode T m u p ≠ 0)
    (s : Finset T.X) : ∃ u : Rk T m, ∀ p ∈ s, encode T m u p ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := h x
    let bad := (insert x s).image (fun y => -(encode T m u y) / (encode T m v y))
    obtain ⟨c,hc⟩ : ∃ c, c ∉ bad := by
      by_contra! hall
      exact (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
        (bad.finite_toSet.subset (fun y _ => hall y))
    refine ⟨u + c • v,?_⟩
    intro y hy he
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    by_cases hz : encode T m v y = 0
    · rw [hz,mul_zero,add_zero] at he
      rcases Finset.mem_insert.mp hy with rfl | h'
      · exact hv hz
      exact hu _ h' he
    apply hc
    apply Finset.mem_image.mpr
    exact ⟨y,hy,(div_eq_iff hz).mpr (eq_neg_of_add_eq_zero_right he).symm⟩

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]

private theorem zero_cut (b : T.A.Pure 1) (t : sec T.L.sheaf ⊤)
    (ht : ∀ p, RegularAt b (fun _ : Fin 1 => t) p) :
    ∃ S : Stage, ∃ _C : Cut S T 0,
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X := by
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
  obtain ⟨H,hb⟩ := slice_submanifold (r := 1) (n := 0) (S := Z) b rfl
    (Strict.zero_closed s 0) (by
      intro p
      obtain ⟨W,a,hw,_,hd⟩ := hj p
      refine ⟨components s a,components_good s a hw,?_,hd⟩
      filter_upwards [W.isOpen.eventually_mem hw] with y hy
      exact hZ a hy)
  let S : Stage := ⟨TopCat.of Z,H.atlas,T.L.data.pullObject H.inclusion⟩
  let C : Cut S T 0 := by
    refine ⟨H.inclusionMap,H.presentation,inferInstance,inferInstance,hb,b,t,hj,?_,
      Adjunction.pull_class T.L H.inclusion⟩
    intro x W a hw he
    exact ⟨⟨x,(hZ a hw).mpr he⟩,rfl⟩
  exact ⟨S,C,inferInstanceAs (T2Space Z),isCompact_iff_compactSpace.mp H.closed.isCompact,
    inferInstanceAs (SecondCountableTopology Z)⟩

variable [ConnectedSpace T.X]

/-- The reduced divisor of a regular section on the compact curve is
finite. A second section of the same power can avoid every one of its points. -/
theorem aux_points (b : T.A.Pure 1)
    (h : ∀ p : T.X, ∃ u : Rk T m, encode T m u p ≠ 0) :
    ∃ S : Stage, ∃ C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) 0,
      T2Space S.X ∧ CompactSpace S.X ∧ SecondCountableTopology S.X ∧
      ∃ u : Rk T m, ∀ y : S.X, encode T m u (C.i.val.base y) ≠ 0 := by
  obtain ⟨t,ht⟩ := aux_regular (T := T) b h
  obtain ⟨S,C,h₂,hc,hs⟩ := zero_cut (T := ⟨T.X,T.A,Line.power T.L m⟩) b t ht
  let _ : DiscreteTopology S.X := discrete_of_pure C.small
  let _ : CompactSpace S.X := hc
  let _ : Finite S.X := finite_of_compact_of_discrete
  let _ := Fintype.ofFinite S.X
  let f : S.X → T.X := C.i.val.base
  obtain ⟨u,hu⟩ := avoid_points h (Finset.univ.image f)
  exact ⟨S,C,h₂,hc,hs,u,fun y => hu _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ y,rfl⟩)⟩

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.aux_points
