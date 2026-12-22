import DPKPCutRank

/-! # Inductive base-point statement along a smooth cut, §2.2 -/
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

open AnalyticGeometry KT3.IdealSequence

namespace Bertini
variable {S T : Stage} {d n : ℕ}

variable [CompactSpace T.X] [ConnectedSpace T.X] (C : Cut S T (n+1))

theorem simple_on_cut (p : S.X) (hb : Base S p) (hs : Simple C.small p) :
    Simple C.large (C.i.val.base p) := by
  intro t ht
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank (C.i.val.base p)
  refine ⟨W,a,hw,?_⟩
  obtain ⟨e⟩ := restricted_line C
  by_cases h : traceSection C e t = 0
  · have h' : cutMap C t = 0 := by
      rw [← trace_map C e t,h,map_zero]
    exact rank_in_kernel C p t a hw ht h'
  exact rank_from_trace C p t a hw e hb hs h

/-- Smooth induction step in the degree-one case of KP, Proposition 2.2(ii).
The cohomological hypothesis lifts sections, hence identifies the base points.
For a nonzero section upstairs either the derivative of its restriction
is onto, or the section lies in the one-dimensional restriction kernel. -/
theorem point_step (h : Subsingleton (Serre.Group T.A (Line.trivial T.A).sheaf 1))
    (hs : PointCondition C.small) : PointCondition C.large := by
  obtain ⟨p,hp,hs'⟩ := hs
  have hb := (hp p).mpr rfl
  refine ⟨C.i.val.base p,fun x => ?_,simple_on_cut C p hb hs'⟩
  rw [same_base C h]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact congrArg C.i.val.base ((hp y).mp hy)
  intro hx
  exact ⟨p,hb,hx.symm⟩

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.simple_on_cut
#print axioms KT3.CI.DP.Down.Bertini.point_step
