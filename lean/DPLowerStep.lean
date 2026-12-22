import DPLowerRank
import DPLowerRestriction

/-! # §2.2. Adding a cut to a transverse tuple on the preceding stage -/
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

variable {S T : Stage} {d r n : ℕ} {C : Cut S T d}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} {t : Fin r → sec S.L.sheaf ⊤}
    {W : Opens T.X} {y : S.X}
variable {Y : TopCat.{0}} {A : Atlas Y} {j : A.object ⟶ S.A.object}
    {bs : S.A.Pure (n+r)}

namespace Restricts
variable (h : Restricts C s t)
include h

theorem full_rank (hd : d = n+r) (tr : IsTransverse j bs t)
    (bt : T.A.Pure (n+(r+1))) : IsTransverse (j ≫ C.i) bt s := by
  subst d
  intro p
  let y := j.val.base p
  obtain ⟨U,a,hy,h0,hD⟩ := C.simple y
  change C.i.val.base y ∈ U at hy
  have h₁ : ∀ x, components (fun _ : Fin 1 => C.definingSection) a x =
      first r (components s a x) := h.head_value a
  have h₂ : ∀ᶠ z in 𝓝 y,
      components (fun _ : Fin 1 => C.definingSection) a (C.i.val.base z) = 0 := by
    filter_upwards [(Atlas.regular_of_morphism C.i y).1.eventually
      (U.isOpen.eventually_mem hy)] with z hz
    exact (C.simple.at_frame z a hz).1
  have h₃ : ∀ᶠ z in 𝓝 y, components t (h.along a) z =
      remaining r (components s a (C.i.val.base z)) := by
    filter_upwards [(Atlas.regular_of_morphism C.i y).1.eventually
      (U.isOpen.eventually_mem hy)] with z hz
    exact funext (h.tail_value a hz)
  have ha : j.val.base p ∈ FlatIdeal.pre C.i U := hy
  obtain ⟨ht,hV⟩ := tr.at_frame p (h.along a) ha
  refine ⟨U,a,hy,?_,flag_rank bt bs (Atlas.regular_of_morphism C.i y)
    (components s a) _ _ (components_good s a hy) h₁ h₂ h₃ hD hV⟩
  funext l
  refine Fin.cases ?_ (fun k => ?_) l
  · exact (congrFun (h.head_value a (C.i.val.base y)) 0).symm.trans (congrFun h0 0)
  exact (h.tail_value a hy k).symm.trans (congrFun ht k)

theorem no_extra (hz : NoOtherZeros j t) : NoOtherZeros (j ≫ C.i) s := by
  intro x U a hx hs
  have h0 : components (fun _ : Fin 1 => C.definingSection) a x = 0 := by
    rw [h.head_value,hs]
    rfl
  obtain ⟨z,hz'⟩ := C.zeros x U a hx h0
  have hu : C.i.val.base z ∈ U := hz'.symm ▸ hx
  have ht : components t (h.along a) z = 0 := by
    funext k
    rw [h.tail_value a hu k,hz',hs]
    rfl
  obtain ⟨p,hp⟩ := hz z _ (h.along a) hu ht
  exact ⟨p,(congrArg C.i.val.base hp).trans hz'⟩

theorem step (hd : d = n+r) (tr : IsTransverse j bs t) (hz : NoOtherZeros j t)
    (bt : T.A.Pure (n+(r+1))) :
    IsTransverse (j ≫ C.i) bt s ∧ NoOtherZeros (j ≫ C.i) s :=
  ⟨h.full_rank hd tr bt,h.no_extra hz⟩

end Restricts

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Restricts.full_rank
#print axioms KT3.CI.DP.Down.Restricts.no_extra
#print axioms KT3.CI.DP.Down.Restricts.step
