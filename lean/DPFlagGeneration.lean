import DPFlagLift
import ANNS.ChapterIII.CartanSections

/-! # §5. From a pointwise nonvanishing family to generation of all stalks -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open Filter
open scoped Topology

variable {X : TopCat.{0}} {AX : Atlas X}
    {L : HolBundle.Object AX 1} {U : Opens X} {x : X} {r : ℕ}

theorem nonzero_open (s : sec L.sheaf ⊤) (hn : ev L s x ≠ 0) :
    ∃ W : Opens X, x ∈ W ∧ ∀ z ∈ W, ev L s z ≠ 0 := by
  obtain ⟨U,hx,⟨e⟩⟩ := slice_frame L.rank x
  have ha : AX.Good (fun z => components (fun _ : Fin 1 => s) e z 0) x :=
    Atlas.extend_good (A := AX) (W := U) (val e le_rfl (resM le_top s)) hx
  have h := ha.continuousAt.eventually_ne ((ev_ne s e hx).mp hn)
  obtain ⟨V,hsub,ho,hx'⟩ := mem_nhds_iff.mp ((U.isOpen.eventually_mem hx).and h)
  exact ⟨⟨V,ho⟩,hx',fun z hz => (ev_ne s e (hsub hz).1).mpr (hsub hz).2⟩

/-- A nonzero value makes the section itself a local generator. -/
theorem local_expression (s : sec L.sheaf ⊤) (hn : ev L s x ≠ 0)
    (hx : x ∈ U) (t : sec L.sheaf U) :
    ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧ ∃ a : R AX.object.space.toRingedSpace W, a • resM le_top s = resM h t := by
  obtain ⟨V,hv,⟨e⟩⟩ := slice_frame L.rank x
  obtain ⟨D,hd,hs⟩ := nonzero_open s hn
  let W := U ⊓ (V ⊓ D)
  have h : W ≤ V := inf_le_right.trans inf_le_left
  let a := val e h (resM le_top s)
  have hu : IsUnit a := by
    apply (Atlas.isUnit_iff (A := AX) (U := W) a).mpr
    intro y
    have he := (ev_ne s e (h y.property)).mp (hs y.val y.property.2.2)
    rw [components_val _ e h y 0,Atlas.value] at he
    exact he
  refine ⟨W,inf_le_left,⟨hx,hv,hd⟩,val e h (resM inf_le_left t) * (↑(hu.unit⁻¹) : R AX.object.space.toRingedSpace W),?_⟩
  apply (Framing.coord e h).injective
  change val e h _ = val e h _
  rw [map_smul,smul_eq_mul,mul_assoc]
  change _ * ((↑(hu.unit⁻¹) : R AX.object.space.toRingedSpace W) * ↑hu.unit) = _
  rw [Units.inv_mul,mul_one]

theorem spans (s : Fin r → sec L.sheaf ⊤) (h : ∀ x, ∃ j, ev L (s j) x ≠ 0) :
    Coherence.Spans L.sheaf s := by
  apply (Coherence.spans_iff_local s).mpr
  intro U _ t x hx
  obtain ⟨j,hj⟩ := h x
  obtain ⟨W,hW,hw,a,ha⟩ := local_expression (s j) hj hx t
  refine ⟨W,hW,le_top,hw,Pi.single j a,?_⟩
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
    exact ha
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,zero_smul]
  exact fun hf => (hf (Finset.mem_univ _)).elim

theorem generated (s : Fin r → sec L.sheaf ⊤) (h : Coherence.Spans L.sheaf s) :
    Cartan.GlobalGeneration L.sheaf :=
  fun x => ⟨r,s,h x trivial⟩

end
end KT3.CI.DP

#print axioms KT3.CI.DP.nonzero_open
#print axioms KT3.CI.DP.local_expression
#print axioms KT3.CI.DP.spans
#print axioms KT3.CI.DP.generated
