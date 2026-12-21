import LinearFirstDensity
import LinearFrameRestriction
import LinearFirstNormal

/-! # The local first divisor and the original line bundle in the torsion case -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

variable {D : LineAtlas i (r+1)}

/-- Local equations for the divisor of the first section, related to
its representatives by units. Only their absolute values need to agree. -/
def FirstDivisor (i : A.object ⟶ AX.object) {M : Modules.Mod AX.object.space.toRingedSpace}
    (s : Fin (r+1) → Frame.sec M ⊤) : Prop :=
  ∃ (G : Y → Opens X) (a : ∀ p, Frame M (G p)) (f l : Y → X → ℂ),
    (∀ p, i.val.base p ∈ G p) ∧
    (∀ p x, x ∈ G p → AX.Good (l p) x ∧ l p x ≠ 0 ∧
      components s (a p) x 0 = l p x * f p x) ∧
    ∀ p q x, x ∈ G p → x ∈ G q → ‖f p x‖ = ‖f q x‖

namespace Selection
variable (S : Selection D n T)

theorem first_dense (b : Frame D.M W) (hx : x ∈ iSup S.domain) (hw : x ∈ W) :
    x ∈ closure {z | components D.s b z 0 ≠ 0} := by
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
  have hs := (S.prod j).domain_src (S.width j) hj
  have hd := (S.prod j).first_dense hs
  apply mem_closure_iff.mpr
  intro V ho hv
  have hg : x ∈ D.G (S.g j) := ((S.prod j).sub hs).1
  obtain ⟨z,⟨hz,hz',hgz⟩,hn⟩ := mem_closure_iff.mp hd (V ∩ (↑(W ⊓ D.G (S.g j)) : Set X))
    (ho.inter (W ⊓ D.G (S.g j)).isOpen) ⟨hv,hw,hg⟩
  refine ⟨z,hz,fun he => hn ?_⟩
  have e : D.w (S.g j) z 0 = ratio (D.frame (S.g j)) b z * components D.s b z 0 :=
    congrFun (components_change D.s (D.frame (S.g j)) b hgz hz') 0
  rw [e,he,mul_zero]

include S in
theorem flat_first [T2Space Y] (h : FirstDivisor i D.s) :
    ∃ V : Opens X, V ≤ T ∧ (∀ y, i.val.base y ∈ V) ∧ FlatOn D.M V := by
  obtain ⟨G,a,f,l,hg,hl,ht⟩ := h
  choose b hb using fun y => frame_of_unit (a y) le_rfl (l := l y)
    (fun _ hx => (hl y _ hx).1) (fun _ hx => (hl y _ hx).2.1)
  have he (y : Y) (z : X) (hz : z ∈ G y) : components D.s (b y) z 0 = f y z := by
    have e := components_change D.s (a y) (b y) hz hz
    rw [hb y _ hz] at e
    exact mul_left_cancel₀ (hl y _ hz).2.1 ((congrFun e 0).symm.trans (hl y _ hz).2.2)
  let V := iSup S.domain ⊓ iSup G
  refine ⟨V,inf_le_of_left_le (iSup_le S.domain_sub),?_,?_⟩
  · intro y
    have cov : iSup S.base = ⊤ := S.middle_cov
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show y ∈ iSup S.base by rw [cov]; trivial)
    exact ⟨Opens.mem_iSup.mpr ⟨j,(S.domain_trace j y).mpr hj⟩,Opens.mem_iSup.mpr ⟨y,hg y⟩⟩
  apply flat_of_frames (V := V) D.inv G b (fun x => Opens.mem_iSup.mp x.property.2)
  intro p q x hx hp hq
  apply first_ratio (b p) (b q) hp hq (S.first_dense (b q) hx.1 hq)
  intro z hz
  rw [he _ _ hz.1,he _ _ hz.2,ht p q z hz.1 hz.2]

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.first_dense
#print axioms KT3.CI.Selection.flat_first
