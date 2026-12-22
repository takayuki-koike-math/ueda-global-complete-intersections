import DPBertiniFlag
import DPGenericDual
import DPHilbertSections

/-! # The complete linear system and smoothness at a base point -/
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


/-- Coordinates for global sections, including uniqueness. -/
def Complete (s : Fin n → sec T.L.sheaf ⊤) : Prop :=
  ∀ t : sec T.L.sheaf ⊤, ∃! c : H n, t = ∑ k, T.A.object.scalar (c k) • s k

def Base (T : Stage) (x : T.X) : Prop :=
  ∀ t : sec T.L.sheaf ⊤, x ∈ Strict.zeroSet (fun _ : Fin 1 => t) 0

def Simple (b : T.A.Pure N) (x : T.X) : Prop :=
  ∀ t : sec T.L.sheaf ⊤, t ≠ 0 → ∃ (W : Opens T.X) (a : Frame T.L.sheaf W),
    x ∈ W ∧ Function.Surjective (fderiv ℂ
      (components (fun _ : Fin 1 => t) a ∘ (b.coord x).symm) (b.coord x x))

variable {s : Fin n → sec T.L.sheaf ⊤}

theorem Complete.base_iff (h : Complete s) : Base T x ↔ ∀ i, x ∈ Strict.zeroSet s i := by
  constructor
  · intro hx i
    exact fun W a hw => hx (s i) W a hw
  intro hx t W a hw
  obtain ⟨c,rfl,_⟩ := h t
  change components (combine s (fun _ : Fin 1 => c)) a x 0 = 0
  rw [combination s _ a hw]
  exact Finset.sum_eq_zero fun i _ => by rw [(Strict.zero_iff s a hw i).mp (hx i),mul_zero]

theorem Complete.nonzero (h : Complete s) {c : H n} (hc : c ≠ 0) :
    (∑ k, T.A.object.scalar (c k) • s k) ≠ 0 := by
  intro e
  apply hc
  exact (h 0).unique e.symm (by simp)

theorem Complete.onto (h : Complete s) (b : T.A.Pure (N+1)) (hx : Base T x)
    (hs : Simple b x) (a : Frame T.L.sheaf U) (hu : x ∈ U) :
    Function.Surjective (fderiv ℂ (components s a ∘ (b.coord x).symm) (b.coord x x)) := by
  have hz : components s a x = 0 :=
    funext fun i => (Strict.zero_iff s a hu i).mp (h.base_iff.mp hx i)
  apply jet_surjective_frames b s a hu hz
  intro c hc
  exact hs _ (h.nonzero hc)

theorem Complete.transverse (h : Complete s) (b : T.A.Pure (N+1))
    (hs : ∀ x, Base T x → Simple b x) : TransverseBase b s := by
  intro y hy
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank y
  have hb := h.base_iff.mpr hy
  exact ⟨W,a,hw,fun _ => h.onto b hb (hs y hb) a hw⟩

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.Complete.base_iff
#print axioms KT3.CI.DP.Down.Bertini.Complete.nonzero
#print axioms KT3.CI.DP.Down.Bertini.Complete.onto
#print axioms KT3.CI.DP.Down.Bertini.Complete.transverse
