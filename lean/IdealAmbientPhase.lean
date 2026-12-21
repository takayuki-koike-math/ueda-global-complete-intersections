import IdealProductClosure
import FlatExtensionGauge
import ProductPoleOverlap

/-! # The unitary factors on the actual ambient overlaps -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.LocalChoice
open IdealSequence SerreRestriction StepTwo DivisorSystem CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n : ℕ} {p : Y} {G T : Opens X}
    {b : Descent.Frame (sheaf i) G}

open ResidueStalks
namespace Selection
variable (D : Selection i n T)

open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable [T2Space Y]

theorem connected (j : Fin D.m) : IsConnected (D.U j : Set Y) := by
  let d := D.product.d j
  have hs : d '' (D.U j : Set Y) ⊆ d.target :=
    image_subset_iff.mpr (fun _ hu => d.map_source (D.product.sub j hu))
  have ht := (D.convex j).isPreconnected.image d.symm (d.continuousOn_symm.mono hs)
  have eq : d.symm '' (D.product.d j '' (D.U j : Set Y)) = (D.U j : Set Y) :=
    d.symm_image_image_of_subset_source (D.product.sub j)
  rw [eq] at ht
  exact ⟨D.inhabited j,ht⟩

/-- Extend the specified representative itself. Components disjoint from
the hypersurface receive their phases from the same ambient cocycle. -/
theorem extend_phases (r : X → Y) (hr : ContinuousOn r (↑(iSup D.W) : Set X))
    (hid : ∀ y, r (i.val.base y) = y) :
    ∃ M : Edges D.W Torus, Cech.Closed M ∧
      D.product.Normalized (FlatTrace.restrict i.val.base D.product.trace M) := by
  obtain ⟨N,⟨hc,hn⟩,_⟩ := D.product.unique_normalized D.cover D.unitFrames
  obtain ⟨M,hm,eq⟩ := FlatExtension.prescribed i.val.base D.product.trace D.cover
    r hr hid (D.product.product_contractible D.hasProducts D.convex D.inhabited)
    D.connected N hc
  exact ⟨M,hm,eq.symm ▸ hn⟩

variable (M : Edges D.W Torus)

omit [T2Space Y] in
theorem phase_local (j k : Fin D.m) (x : X) (hx : x ∈ D.W j ⊓ D.W k) :
    ∀ᶠ z in 𝓝 x, transition M j k z = transition M j k x := by
  let S : Set X := (D.W j : Set X) ∩ D.W k
  let y : S := ⟨x,hx⟩
  let V := {z : S | Transition.value M j k z = Transition.value M j k y}
  have ho : IsOpen V := (Transition.value_local M j k) {Transition.value M j k y}
  have hv := ((show IsOpen S from (D.W j).isOpen.inter (D.W k).isOpen).isOpenMap_subtypeVal) V ho
  filter_upwards [hv.mem_nhds (show x ∈ Subtype.val '' V from ⟨y,rfl,rfl⟩)] with z hz
  obtain ⟨t,ht,rfl⟩ := hz
  exact congrArg UedaEstimate.point ht

def correction (j k : Fin D.m) (x : X) := transition M j k x * D.product.factor j k x - 1

theorem correction_good (j k : Fin D.m) (x : X) (hx : x ∈ D.W j ⊓ D.W k) :
    AX.Good (D.correction M j k) x := by
  have hf : AX.Good (D.product.factor j k) x :=
    Atlas.extend_good (A := AX) (W := D.product.W j ⊓ D.product.W k) _ hx
  have ha : AnalyticAt ℂ (D.product.factor j k ∘ (AX.chart x).e.symm) ((AX.chart x).e x) := hf
  have ht : AX.Good (fun z => transition M j k x * D.product.factor j k z - 1) x :=
    (analyticAt_const (v := transition M j k x) |>.mul ha).sub (analyticAt_const (v := (1 : ℂ)))
  apply ht.congr
  filter_upwards [D.phase_local M j k x hx] with z h
  rw [correction,h]

theorem correction_zero
    (hn : D.product.Normalized (FlatTrace.restrict i.val.base D.product.trace M))
    (j k : Fin D.m) (y : Y) (hj : y ∈ D.U j) (hk : y ∈ D.U k) :
    D.correction M j k (i.val.base y) = 0 := by
  have ht : transition M j k (i.val.base y) ≠ 0 :=
    norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  have he : transition (FlatTrace.restrict i.val.base D.product.trace M) j k y =
      transition M j k (i.val.base y) :=
    congrArg UedaEstimate.point (FlatTrace.eval i.val.base D.product.trace M j k y hj hk)
  rw [correction,hn j k y hj hk,he,mul_inv_cancel₀ ht,sub_self]

theorem coordinate_identity (j k : Fin D.m) (x : X) (hx : x ∈ D.W j ⊓ D.W k) :
    transition M j k x * D.product.w k x = (1 + D.correction M j k x) * D.product.w j x := by
  rw [D.product.w_change j k x hx,correction]
  ring

end Selection

end KT3.LocalChoice
end
#print axioms KT3.LocalChoice.Selection.connected
#print axioms KT3.LocalChoice.Selection.extend_phases
#print axioms KT3.LocalChoice.Selection.phase_local
#print axioms KT3.LocalChoice.Selection.correction_good
#print axioms KT3.LocalChoice.Selection.correction_zero
#print axioms KT3.LocalChoice.Selection.coordinate_identity
