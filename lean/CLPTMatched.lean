import CLPTMatchedPhase
import LinearRescale
import FlatTrivializations
import NormalNegativeEdge
import ProductCover

/-! # Prescribing the transition germs of ambient flat frames along the submanifold -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 94000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
open IdealSequence HolBundle AnalyticGeometry.Potentials.FlatLines Descent Descent.Frame

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {J K : Type} {U : J → Opens Y} {V : K → Opens Y}

open KT3.SerreRestriction.StepTwo
variable {n : ℕ} (P : ProductCover i U n) (hi : ClosedEmbedding.Presentation i)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N)

include hi in
theorem match_ambient {B : K → Opens X} (cv : iSup B = ⊤)
    (H : Edges B Torus) (h : Cech.Closed H)
    (hu : pullUnit i (Cech.classOf cv H h) = Cech.classOf cov N cl)
    {M : Modules.Mod AX.object.space.toRingedSpace} (b : ∀ k, Frame M (B k))
    (hb : ∀ k l x, x ∈ B k → x ∈ B l → ratio (b k) (b l) x = transition H k l x)
    (j : Y → J) (hj : ∀ p, p ∈ U (j p)) :
    ∃ W : Y → Opens X, ∃ e : ∀ p, Frame M (W p),
      (∀ p, i.val.base p ∈ W p) ∧ (∀ p, W p ≤ P.W (j p)) ∧
      ∀ p q y, i.val.base y ∈ W p → i.val.base y ∈ W q →
        ∀ᶠ x in 𝓝 (show X from i.val.base y),
          ratio (e p) (e q) x = transition N (j p) (j q) y := by
  let V := fun l => FlatIdeal.pre i (B l)
  have hV : iSup V = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (show i.val.base y ∈ iSup B by rw [cv]; trivial)
    exact Opens.mem_iSup.mpr ⟨l,hl⟩
  have htr (l : K) (y : Y) : i.val.base y ∈ B l ↔ y ∈ V l := Iff.rfl
  choose k hk using fun p : Y => Opens.mem_iSup.mp (show p ∈ iSup V by rw [hV]; trivial)
  let R := FlatTrace.restrict (base i) htr H
  have hc : Cech.Closed R := FlatTrace.closed (base i) htr H h
  have he : Cech.classOf hV R hc = Cech.classOf cov N cl :=
    (FlatExtension.class_restrict (base i) htr hV cv H h).trans hu
  obtain ⟨T,a,ht,_,hv,ha⟩ := matched_phase A cov hV N R cl hc he j k hj hk
  choose W hw sw tw using fun p =>
    FlatIdeal.small hi (show i.val.base p ∈ P.W (j p) ⊓ B (k p) from
      ⟨(P.trace (j p) p).mpr (hj p),hk p⟩) (ht p)
  have sb (p : Y) : W p ≤ B (k p) := (sw p).trans inf_le_right
  choose e he' using fun p => frame_of_unit (b (k p)) (sb p)
    (l := fun _ => UedaEstimate.point (a p)) (fun _ _ => analyticAt_const)
    (fun _ _ => norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero))
  refine ⟨W,e,hw,fun p => (sw p).trans inf_le_left,?_⟩
  intro p q y hp hq
  have yp : y ∈ T p := tw p hp
  have yq : y ∈ T q := tw q hq
  filter_upwards [(W p).isOpen.eventually_mem hp,(W q).isOpen.eventually_mem hq,
    FlatTrace.germ (base i) htr H (k p) (k q) y (hv p yp) (hv q yq)] with x xp xq hg
  apply ratio_rescale (b (k p)) (b (k q)) _ _ (sb p xp) (sb q xq) xp xq
  rw [he' p x xp,he' q x xq,hb _ _ _ (sb p xp) (sb q xq),hg]
  exact ha p q y yp yq

variable [T2Space X] [CompactSpace X]
include hi in
theorem matched (m : ℕ) (u : Cech.Class X Torus)
    (hu : pullUnit i u = -(m • Cech.classOf cov N cl))
    (j : Y → J) (hj : ∀ p, p ∈ U (j p)) :
    ∃ W : Y → Opens X, ∃ e : ∀ p, Frame (FlatPicard.realize AX u).sheaf (W p),
      (∀ p, i.val.base p ∈ W p) ∧ (∀ p, W p ≤ P.W (j p)) ∧
      ∀ p q y, i.val.base y ∈ W p → i.val.base y ∈ W q →
        ∀ᶠ x in 𝓝 (show X from i.val.base y),
          ratio (e p) (e q) x = (transition N (j p) (j q) y)⁻¹ ^ m := by
  obtain ⟨K,_,B,cv,_,rep⟩ := class_cover AX
  obtain ⟨z,h,rfl⟩ := rep Torus u
  let H := marks B z
  let F := FlatPicard.realize AX (Cech.classOf cv H h)
  have eq : sheafI AX.object (Cech.classOf cv H h) = Line.cl F := (FlatPicard.realize_class AX _).symm
  let b := FlatPicard.frames F cv h eq
  have hb (k l : K) (x : X) (hx : x ∈ B k) (hy : x ∈ B l) :
      ratio (b k) (b l) x = transition H k l x :=
    (ratio_val (b k) (b l) ⟨x,hx,hy⟩).trans (FlatPicard.factor F cv h eq k l ⟨x,hx,hy⟩)
  obtain ⟨W,e,hw,hs,he⟩ := match_ambient P hi cov (FlatPicard.negative N m)
    (FlatPicard.negative_closed cl m) cv H h (hu.trans (FlatPicard.negative_class cov cl m).symm) b hb j hj
  refine ⟨W,e,hw,hs,?_⟩
  intro p q y hp hq
  filter_upwards [he p q y hp hq] with x hx
  rw [hx,FlatPicard.negative_transition]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.match_ambient
#print axioms KT3.CI.CLPT.matched
