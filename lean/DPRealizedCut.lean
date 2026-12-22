import DPDown
import DPUpFlagCut
import DPLiftCurveAny

/-! # Successive strict transforms, including the bottom curve -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

open AnalyticGeometry KodairaEmbedding
attribute [local instance] OrderedCech.has_ext

namespace KT3.CI.DP
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal

open PointBlowup

namespace Realizes
variable {S T : Stage} [T2Space S.X] [CompactSpace S.X] [T2Space T.X]
    {Z W : Stage} {π : Z.A.object ⟶ S.A.object} {ρ : W.A.object ⟶ T.A.object}

theorem next {k : ℕ} (C : Cut S T (k+2)) {p : S.X} {q : T.X}
    {c : Center S.A p (k+1)} {d : Center T.A q (k+2)}
    (u : Realizes S c Z π) (v : Realizes T d W ρ) (h : C.i.val.base p = q) :
    ∃ D : Cut Z W (k+2), D.i ≫ ρ = π ≫ C.i := by
  cases u
  cases v
  exact ⟨Up.cut C c d h,Up.cut_comp C c d h⟩

attribute [local instance] CurveIndex.carrierCompact

theorem first [SecondCountableTopology S.X] (C : Cut S T 1) (p : S.X)
    {d : Center T.A (C.i.val.base p) 1} (w : Realizes T d W ρ) (b : S.A.Pure 1) :
    ∃ L : HolBundle.Object S.A 1,
      Line.cl L = (show Picard.Classes S.A.object from Line.cl S.L) -
        pic (pointDivisor S.A.manifold (S.A.pure_iff.mpr b) p) ∧
      ∃ D : Cut ⟨S.X,S.A,L⟩ W 1, D.i ≫ ρ = C.i := by
  cases w
  let := C.countable
  obtain ⟨j,hj,he,hL⟩ := Strict.lift_exists d C.closed b C.large T.L C.simple C.zeros
  have hr := Strict.range_of_lift d C.closed b j he
  obtain ⟨t,⟨_,ht,hz⟩,_⟩ := Strict.global_sections (n := 1) d C.large C.simple C.zeros
    C.closed j hr (d.pure C.large)
  let g := ResidueStalks.immersion hj
  let L := (Blow.corrected d T.L).data.pullObject g.regular
  have hl : Intersection.restrictLine j (Line.cl (Blow.corrected d T.L)) = Line.cl L := by
    have hr' : j = Atlas.morphism g.regular := Atlas.unique g.regular (fun _ => rfl)
    rw [hr']
    exact Adjunction.pull_class _ _
  have et : t = (fun _ : Fin 1 => t 0) := funext fun _ => congrArg t (Subsingleton.elim _ _)
  rw [et] at ht hz
  refine ⟨L,?_,⟨j,hj,d.separated,d.countable,b,d.pure C.large,t 0,ht,hz,hl⟩,he⟩
  rw [← hl,hL,C.line]

end Realizes

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Realizes.next
#print axioms KT3.CI.DP.Realizes.first
