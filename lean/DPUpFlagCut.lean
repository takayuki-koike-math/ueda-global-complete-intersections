import DPUpFlagLine
import DPTransformLine
import DPGlobalSections

/-! # §5. Consecutive strict transforms form a geometric cut

The blow-up of the lower member of the flag is the strict transform.
Its image is cut out transversely by the divided global section, and
the corrected polarization restricts to the next corrected polarization. -/
open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Up
noncomputable section
open AnalyticGeometry
attribute [local instance] OrderedCech.has_ext

open Descent.Frame

variable {S T : Stage} [T2Space S.X] [T2Space T.X] [CompactSpace S.X] {k : ℕ}
    (C : Cut S T (k+2)) {p : S.X} {q : T.X}
    (c : Center S.A p (k+1)) (d : Center T.A q (k+2)) (h : C.i.val.base p = q)

theorem cut_section :
    ∃ t : sec (Blow.corrected d T.L).sheaf ⊤,
      IsTransverse (liftMap c d C.closed h) (d.pure C.large) (fun _ : Fin 1 => t) ∧
      NoOtherZeros (liftMap c d C.closed h) (fun _ : Fin 1 => t) := by
  subst q
  obtain ⟨t,⟨_,hs,hz⟩,_⟩ := Strict.global_sections (n := k+2) d C.large C.simple C.zeros
    C.closed (liftMap c d C.closed rfl) (liftMap_range c d C.closed rfl) (d.pure C.large)
  refine ⟨t 0,?_⟩
  rw [show (fun _ : Fin 1 => t 0) = t from funext fun j => congrArg t (Subsingleton.elim 0 j)]
  exact ⟨hs,hz⟩

def cut : Cut (pointStage S c) (pointStage T d) (k+2) where
  i := liftMap c d C.closed h
  closed := liftMap_closed c d C.closed h
  t2 := d.separated
  countable := by
    let := C.countable
    exact d.countable
  small := c.pure C.small
  large := d.pure C.large
  definingSection := (cut_section C c d h).choose
  simple := (cut_section C c d h).choose_spec.1
  zeros := (cut_section C c d h).choose_spec.2
  line := corrected_restrict c d C.closed h S.L T.L C.line

theorem cut_comp : (cut C c d h).i ≫ d.morphism = c.morphism ≫ C.i :=
  liftMap_comp c d C.closed h

theorem cut_range :
    Set.range (show c.space → d.space from (cut C c d h).i.val.base) =
      Strict.transform d (Set.range (show S.X → T.X from C.i.val.base)) :=
  liftMap_range c d C.closed h

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.cut_section
#print axioms KT3.CI.DP.Up.cut
#print axioms KT3.CI.DP.Up.cut_comp
#print axioms KT3.CI.DP.Up.cut_range
