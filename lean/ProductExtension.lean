import ProductExtensionRay

/-! # Coordinate changes on closures of mixed base regions

Only the first chart requires a larger ideal frame. The second chart
contains the closed inner region, so its original frame is enough. -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}

    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)

open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes

open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

open AnalyticGeometry.Adjunction
open Descent.Frame
variable {V W : Opens X} {x : X}

open Asymptotics

open KT3.Primitive
variable {n : ℕ} {N : Edges O Torus}

namespace ProductCover
variable (P : ProductCover i O n)
open DivisorSystem

structure Extension (V : J → Set Y) where
  inner : ∀ k, closure (V k) ⊆ (O k : Set Y)
  larger : J → Opens X
  frame : ∀ j, Descent.Frame (sheaf i) (larger j)
  contains : ∀ j p, p ∈ closure (O j : Set Y) → i.val.base p ∈ larger j
  ambient : ∀ j, (larger j : Set X) ⊆ (P.c j).source
  base : ∀ j, closure (O j : Set Y) ⊆ (P.d j).source
  agrees : ∀ j x, x ∈ larger j → x ∈ P.W j →
    Atlas.extend (eqn (frame j)) x = Atlas.extend (eqn (P.frame j)) x

namespace Extension
variable {P} {V : J → Set Y} (E : P.Extension V)

def ratio (j k : J) : X → ℂ :=
  Atlas.extend (A := AX) (W := E.larger j ⊓ P.W k)
    (Descent.Frame.coeff (E.frame j) (P.frame k) inf_le_left inf_le_right)

theorem ratio_good {j k : J} (hj : x ∈ E.larger j) (hk : x ∈ P.W k) :
    AX.Good (E.ratio j k) x :=
  Atlas.extend_good (A := AX) (W := E.larger j ⊓ P.W k) _ ⟨hj,hk⟩

def line (j : J) (z : Y × ℂ) := (scalarBlocks n).symm (P.d j z.1,z.2)

include E in
theorem center {j : J} {p : Y} (hp : p ∈ closure (O j : Set Y)) :
    line (P := P) j (p,0) = P.c j (i.val.base p) := by
  let := mem_closure_iff_nhdsWithin_neBot.mp hp
  have h : ContinuousAt (fun y => (scalarBlocks n).symm (P.d j y,0)) p :=
    (scalarBlocks n).symm.continuous.continuousAt.comp
      (((P.d j).continuousAt (E.base j hp)).prodMk continuousAt_const)
  have h' : ContinuousAt (fun y => P.c j (i.val.base y)) p :=
    ((P.c j).continuousAt (E.ambient _ (E.contains _ _ hp))).comp (Atlas.regular_of_morphism i p).1
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto.mono_left nhdsWithin_le_nhds)
    (h'.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using P.center_coords hy)

include E in
theorem center_ray {j : J} {p : Y} (hp : p ∈ closure (O j : Set Y)) :
    P.ray j p 0 = i.val.base p := by
  change (P.c j).symm (line (P := P) j (p,0)) = _
  rw [E.center hp,(P.c j).left_inv (E.ambient _ (E.contains _ _ hp))]

include E in
theorem line_cont {j : J} {p : Y} (hp : p ∈ closure (O j : Set Y)) :
    ContinuousAt (line (P := P) j) (p,0) := by
  have h : ContinuousAt (fun z : Y × ℂ => (P.d j z.1,z.2)) (p,0) :=
    (((P.d j).continuousAt (E.base j hp)).comp (f := Prod.fst) continuousAt_fst).prodMk
      continuousAt_snd
  exact (scalarBlocks n).symm.continuous.continuousAt.comp h

include E in
theorem family_cont {j : J} {p : Y} (hp : p ∈ closure (O j : Set Y)) :
    ContinuousAt (fun z : Y × ℂ => P.ray j z.1 z.2) (p,0) := by
  have ht : line (P := P) j (p,0) ∈ (P.c j).target := by
    rw [E.center hp]
    exact (P.c j).map_source (E.ambient _ (E.contains _ _ hp))
  exact ((P.c j).symm.continuousAt ht).comp (E.line_cont hp)

theorem analytic_ray {j k : J} {p : Y} {w : ℂ}
    (ht : line (P := P) j (p,w) ∈ (P.c j).target)
    (hj : P.ray j p w ∈ E.larger j) (hk : P.ray j p w ∈ P.W k) :
    BaseAnalyticAt A (P.projectBase k ∘ P.ray j p) w ∧
    AnalyticAt ℂ (fun z => z * E.ratio j k (P.ray j p z)) w := by
  let x := P.ray j p w
  let f := fun z : ℂ => (scalarBlocks n).symm (P.d j p,z)
  have h : AnalyticAt ℂ f w := (scalarBlocks n).symm.analyticAt _ |>.comp
    (f := fun z : ℂ => (P.d j p,z)) (analyticAt_const.prod analyticAt_id)
  have he : f w = P.c j x := ((P.c j).right_inv ht).symm
  have hx : x ∈ (P.c j).source := E.ambient _ hj
  have hb := P.regular hk
  have ha := ((Atlas.coordinates (P.ambient j) (A.admits_chart (P.projectBase k x))
    hx (A.mem _)).mp hb).2
  have hr := (Atlas.good_iff (P.ambient j) hx).mp (E.ratio_good hj hk)
  exact ⟨⟨hb.1.comp (((P.c j).symm.continuousAt ht).comp (f := f) h.continuousAt),
      ha.comp_of_eq h he⟩,analyticAt_id.mul (hr.comp_of_eq h he)⟩

def changes : CompactChanges A O V where
  base j k p := P.projectBase k ∘ P.ray j p
  L j k p := E.ratio j k ∘ P.ray j p
  inner := E.inner
  base_cont := by
    intro j k p hp
    have hj := closure_mono inter_subset_left hp
    have hk := E.inner k (closure_mono inter_subset_right hp)
    have hx : P.ray j p 0 ∈ P.W k := by rw [E.center_ray hj]; exact (P.trace k p).mpr hk
    exact (P.regular hx).1.comp (x := (p,0)) (f := fun z : Y × ℂ => P.ray j z.1 z.2) (E.family_cont hj)
  ratio_cont := by
    intro j k p hp
    have hj := closure_mono inter_subset_left hp
    have hk := E.inner k (closure_mono inter_subset_right hp)
    have hx : P.ray j p 0 ∈ P.W k := by rw [E.center_ray hj]; exact (P.trace k p).mpr hk
    have hy : P.ray j p 0 ∈ E.larger j := by rw [E.center_ray hj]; exact E.contains j p hj
    exact (E.ratio_good hy hx).continuousAt.comp (x := (p,0)) (f := fun z : Y × ℂ => P.ray j z.1 z.2) (E.family_cont hj)
  analytic := by
    intro j k p hp
    have hj := closure_mono inter_subset_left hp
    have hk := E.inner k (closure_mono inter_subset_right hp)
    have ht : line (P := P) j (p,0) ∈ (P.c j).target := by
      rw [E.center hj]
      exact (P.c j).map_source (E.ambient _ (E.contains _ _ hj))
    have hx : P.ray j p 0 ∈ P.W k := by rw [E.center_ray hj]; exact (P.trace k p).mpr hk
    have hy : P.ray j p 0 ∈ E.larger j := by rw [E.center_ray hj]; exact E.contains j p hj
    filter_upwards [(E.line_cont hj).eventually ((P.c j).open_target.eventually_mem ht),
      (E.family_cont hj).eventually ((E.larger j).isOpen.eventually_mem hy),
      (E.family_cont hj).eventually ((P.W k).isOpen.eventually_mem hx)] with z hz hl hr
    exact E.analytic_ray hz hl hr

end Extension
end ProductCover
end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Extension.changes
