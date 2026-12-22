import DPFlagStep
import CLPTBundleFrame

/-! # §2.2. Restricting the residual sections along one member of the flag -/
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

/-- The first member is the cut. The remaining sections are the given
sections on the preceding stage under a common line isomorphism. -/
structure Restricts {S T : Stage} {d r : ℕ} (C : Cut S T d)
    (s : Fin (r+1) → sec T.L.sheaf ⊤) (t : Fin r → sec S.L.sheaf ⊤) where
  head : s 0 = C.definingSection
  line : S.L.sheaf ≅ FlatIdeal.pull C.i T.L.sheaf
  tail : ∀ j : Fin r, line.hom.val.app (op ⊤) (t j) =
    PullbackStalk.pullSection (ringed C.i) T.L.sheaf ⊤ (s j.succ)

variable {S T : Stage} {d r n : ℕ} {C : Cut S T d}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} {t : Fin r → sec S.L.sheaf ⊤}
    {W : Opens T.X} {y : S.X}

namespace Restricts

variable (h : Restricts C s t) (a : Frame T.L.sheaf W)

def along : Frame S.L.sheaf (FlatIdeal.pre C.i W) :=
  CLPT.BundleFrame.move h.line (FlatIdeal.along C.i a)

include h in
theorem head_value (x : T.X) :
    components (fun _ : Fin 1 => C.definingSection) a x =
      fun _ => components s a x 0 := by
  funext j
  unfold components
  rw [h.head]

theorem tail_value (hy : C.i.val.base y ∈ W) (j : Fin r) :
    components t (h.along a) y j = components s a (C.i.val.base y) j.succ := by
  let u : Fin 1 → sec T.L.sheaf ⊤ := fun _ => s j.succ
  have he : components (pullFirst C.i u) (FlatIdeal.along C.i a) y 0 =
      components s a (C.i.val.base y) j.succ := first_eval C.i u a hy 0
  refine Eq.trans ?_ he
  let z : FlatIdeal.pre C.i W := ⟨y,hy⟩
  rw [show components t (h.along a) y j = _ from components_val t (h.along a) le_rfl z j,
    show components (pullFirst C.i u) (FlatIdeal.along C.i a) y 0 = _ from
      components_val (pullFirst C.i u) (FlatIdeal.along C.i a) le_rfl z 0]
  have hr := CLPT.res_apply h.line.hom (show FlatIdeal.pre C.i W ≤ ⊤ from le_top) (t j)
  rw [h.tail] at hr
  exact congrArg (fun v => S.A.object.value z (val (FlatIdeal.along C.i a) le_rfl v)) hr.symm

end Restricts

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Restricts.head_value
#print axioms KT3.CI.DP.Down.Restricts.tail_value
