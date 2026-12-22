import DPConnectDisk
import DPConnectCut

/-! # §2.1. Restricting one more defining section to a connected member -/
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
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
variable {T : Stage} {r : ℕ}


variable {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)} (hr : FullRank s b)

include hr in
/-- No connectedness or nonemptiness is required for the new divisor. -/
theorem FullRank.next_connected (j : Fin (r+1))
    (B : Member T (partialZero s (j.val+1)) (j.val+2)) (hl : B.Lifts)
    (g : B.V.L.data.Metric) (hg : g.IsPositive) :
    ConnectedSpace (partialZero s j.val) := by
  obtain ⟨H,hb⟩ := hr.submanifold j
  let S : Stage := ⟨TopCat.of (partialZero s j.val), H.atlas,T.L.data.pullObject H.inclusion⟩
  have h := hr.member_rank j B hl
  obtain ⟨i,hi,he⟩ := B.factor (Y := S.X) (A := S.A) H.inclusionMap H.presentation
    (fun y => ((partial_next s j _).mp y.property).1)
  have co (y : S.X) : B.incl.val.base (i.val.base y) = H.inclusionMap.val.base y :=
    congrArg (fun f : H.atlas.object ⟶ T.A.object => f.val.base y) he
  have e : Nonempty (Cut S B.V (j.val+1)) := by
    refine ⟨⟨i,hi,B.t2,B.countable,hb,B.b,B.restrict (s j),?_,?_,?_⟩⟩
    · intro y
      let x : B.V.X := i.val.base y
      have hz : B.incl.val.base x ∈ Strict.zeroSet s j := by
        rw [show B.incl.val.base x = _ from co y]
        exact ((partial_next s j _).mp y.property).2
      obtain ⟨W,a,hw,ha⟩ := h x hz
      refine ⟨_,B.along a,hw,?_,?_⟩
      · rw [B.value (s := s) j a hw,(Strict.zero_iff s a hw j).mp hz]
        rfl
      · have eq : components (fun _ : Fin 1 => B.restrict (s j)) (B.along a) ∘
            (B.b.coord x).symm =ᶠ[𝓝 (B.b.coord x x)]
            (fun z (_ : Fin 1) => components s a (B.incl.val.base z) j) ∘ (B.b.coord x).symm := by
          filter_upwards [((B.b.coord x).tendsto_symm (B.b.mem x)).eventually
            (B.incl.val.base.hom.continuous.continuousAt.eventually
              (W.isOpen.eventually_mem hw))] with z hz'
          exact B.value (s := s) j a hz'
        rwa [eq.fderiv_eq]
    · intro x U e hu hu0
      obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank (B.incl.val.base x)
      have hz : B.incl.val.base x ∈ Strict.zeroSet s j := by
        apply (Strict.zero_iff s a hw j).mpr
        have eq := (B.value (s := s) j a hw).symm
        rw [components_change _ _ e (show x ∈ FlatIdeal.pre B.incl W from hw) hu,
          hu0,smul_zero] at eq
        exact congrFun eq 0
      have hy := (partial_next s j _).mpr ⟨B.contains x,hz⟩
      let y : S.X := ⟨B.incl.val.base x,hy⟩
      exact ⟨y,B.closed.closed.injective (co y)⟩
    · rw [← B.line,← Intersection.restrict_comp,he]
      exact Adjunction.pull_class T.L H.inclusion
  let := B.connected
  let := B.compact
  exact e.some.connected g hg

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.FullRank.next_connected
