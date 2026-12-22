import CLPTLift

/-! # Local lifting with the obstruction supported on a closed subset -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame
open scoped Classical
namespace KT3.CI.CLPT
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X : TopCat.{0}} {AX : Atlas X} {K M : Serre.Coefficients AX}
    (f : K ⟶ M) [Mono f]

/-- A section of M locally lies in K at every point off Z. -/
def OntoOff (Z : Set X) : Prop :=
  ∀ (x : X), x ∉ Z → ∀ (T : Opens X), x ∈ T → ∀ t : sec M T,
    ∃ (W : Opens X) (h : W ≤ T) (b : sec K W), x ∈ W ∧
      f.val.app (op W) b = resM h t

/-- It suffices to prescribe lifts on a cover of Z and check their
compatibility in a neighborhood of each point of Z. -/
theorem lift_along (hz : Subsingleton (Serre.Group AX K 1))
    {Z : Set X} (hZ : IsClosed Z) (off : OntoOff f Z)
    {J : Type} {U : J → Opens X} (cov : ∀ x ∈ Z, ∃ j, x ∈ U j) (s : ∀ j, sec M (U j))
    (he : ∀ j k (x : X), x ∈ Z → x ∈ U j → x ∈ U k →
      ∃ (W : Opens X) (hj : W ≤ U j) (hk : W ≤ U k) (b : sec K W), x ∈ W ∧
        f.val.app (op W) b = resM hj (s j) - resM hk (s k)) :
    ∃ S : sec M ⊤, ∀ j, ∃ b : sec K (U j),
      f.val.app (op (U j)) b = s j - resM le_top S := by
  let V : Option J → Opens X
    | none => ⟨Zᶜ,hZ.isOpen_compl⟩
    | some j => U j
  let t : ∀ j, sec M (V j)
    | none => 0
    | some j => s j
  have cover : iSup V = ⊤ := by
    apply top_unique
    intro x _
    apply Opens.mem_iSup.mpr
    by_cases hx : x ∈ Z
    · obtain ⟨j,hj⟩ := cov x hx
      exact ⟨some j,hj⟩
    exact ⟨none,hx⟩
  suffices h : ∃ S : sec M ⊤, ∀ j, ∃ b : sec K (V j),
      f.val.app (op (V j)) b = t j - resM le_top S from by
    obtain ⟨S,hs⟩ := h
    exact ⟨S,fun j => hs (some j)⟩
  apply lift_local f hz cover t
  intro j k x hj hk
  by_cases hx : x ∈ Z
  · cases j with
    | none => exact False.elim (hj hx)
    | some j =>
      cases k with
      | none => exact False.elim (hk hx)
      | some k => exact he j k x hx hj hk
  obtain ⟨W,h,b,hw,hb⟩ := off x hx (V j ⊓ V k) ⟨hj,hk⟩
    (resM inf_le_left (t j) - resM inf_le_right (t k))
  refine ⟨W,h.trans inf_le_left,h.trans inf_le_right,b,hw,hb.trans ?_⟩
  have sub {T : Opens X} (i : W ≤ T) (a b : sec M T) :
      resM i (a - b) = resM i a - resM i b := map_sub _ _ _
  rw [sub,res_comp,res_comp]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.lift_along
