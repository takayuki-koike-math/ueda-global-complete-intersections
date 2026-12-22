import DPLowerSelected

/-! # §2.2. Regular partial intersections from the Jacobian in the ambient space

For 0 ≤ j ≤ r we impose exactly the sections s_j, …, s_r. The
hypothesis is full rank at every common zero of this subtuple, in
some holomorphic frame of the original polarization at that point.
-/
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
variable {T : Stage} {r : ℕ}
    (s : Fin (r+1) → sec T.L.sheaf ⊤)

def suffixIndex (j : Fin (r+1)) (k : Fin (r-j.val+1)) : Fin (r+1) :=
  ⟨j.val+k.val,by omega⟩

def suffix (j : Fin (r+1)) (k : Fin (r-j.val+1)) : sec T.L.sheaf ⊤ :=
  s (suffixIndex j k)

theorem suffix_initial (j : Fin (r+1)) : suffix s j 0 = s j := rfl

theorem suffix_zero (j : Fin (r+1)) {x : T.X}
    {W : Opens T.X} (a : Frame T.L.sheaf W) (hx : x ∈ W) :
    x ∈ partialZero s j.val ↔ components (suffix s j) a x = 0 := by
  constructor
  · intro h
    funext k
    exact (Strict.zero_iff s a hx (suffixIndex j k)).mp (h _ (Nat.le_add_right _ _))
  · intro h l hl
    let k : Fin (r-j.val+1) := ⟨l.val-j.val,by omega⟩
    have he : suffixIndex j k = l := Fin.ext (Nat.add_sub_of_le hl)
    apply (Strict.zero_iff s a hx l).mpr
    rw [← he]
    exact congrFun h k

theorem partial_closed (j : Fin (r+1)) : IsClosed (partialZero s j.val) := by
  have e : partialZero s j.val = ⋂ l : Fin (r+1), ⋂ (_ : j.val ≤ l.val), Strict.zeroSet s l := by
    ext x
    simp only [partialZero,Set.mem_ofPred_eq,Set.mem_iInter]
  rw [e]
  exact isClosed_iInter (fun l => isClosed_iInter (fun _ => Strict.zero_closed s l))

def FullRank (b : T.A.Pure (r+2)) : Prop :=
  ∀ (j : Fin (r+1)) (x : T.X), x ∈ partialZero s j.val →
    ∃ (W : Opens T.X) (a : Frame T.L.sheaf W), x ∈ W ∧
      Function.Surjective (fderiv ℂ (components (suffix s j) a ∘ (b.coord x).symm)
        (b.coord x x))

variable {s} {b : T.A.Pure (r+2)} (h : FullRank s b)
    (hc : ∀ j : Fin (r+1), ConnectedSpace (partialZero s j.val))

include h in
theorem FullRank.submanifold (j : Fin (r+1)) :
    ∃ H : IsSubmanifold T.A (partialZero s j.val), H.atlas.Pure (j.val+1) := by
  apply slice_submanifold (r := r-j.val+1) b (by omega) (partial_closed s j)
  intro p
  obtain ⟨W,a,hw,ha⟩ := h j p p.property
  refine ⟨components (suffix s j) a,components_good _ a hw,?_,ha⟩
  filter_upwards [W.isOpen.eventually_mem hw] with x hx
  exact suffix_zero s j a hx

include h hc in
theorem FullRank.selected : Selected s :=
  ⟨fun j => (h.submanifold j).choose,fun j => (h.submanifold j).choose_spec,hc⟩

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.suffix_initial
#print axioms KT3.CI.DP.Down.suffix_zero
#print axioms KT3.CI.DP.Down.partial_closed
#print axioms KT3.CI.DP.Down.FullRank.submanifold
#print axioms KT3.CI.DP.Down.FullRank.selected
