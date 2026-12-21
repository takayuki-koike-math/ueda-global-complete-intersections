import SliceLocusProductsAdmits
import SliceZero

/-! # Restriction of the selected ambient cover to the slice, in the same line frames -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

open Metric
namespace Selection
variable {i : A.object ⟶ AX.object} {D : LineAtlas i (r+1)} {T : Opens X}
    (S : Selection D n T) (v : H r)
    [T2Space Y] [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}
    (h : IsTransverse i bx D.s) (H' : IsSubmanifold AX (branch i D.s v))

def diskPatch (j : Fin S.count) :
    Patch (X := TopCat.of (branch i D.s v)) A H'.atlas
      (fun p => ⟨i.val.base p,h.mem_branch v p⟩) (S.base j) n 1 where
  c := S.diskAxis v h j
  d := (S.prod j).d
  split := Slice.blocks n 1
  ambient := S.diskAxis_admitted v h H' j
  axis := (S.prod j).axis
  trace p hp := by
    obtain ⟨_,hd,he⟩ := (S.prod j).trace (S.small j (subset_closure hp))
    have hf : Slice.first n (r+1) ((S.prod j).c (i.val.base p)) = (S.prod j).d p :=
      congrArg Prod.fst he
    have hw : D.w (S.g j) (i.val.base p) = 0 := D.zero_at h (S.main.sub j p hp)
    refine ⟨(S.diskChart_trace j v h p).mpr hp,hd,?_⟩
    rw [S.diskAxis_read]
    exact Prod.ext hf (funext fun _ => congrFun hw 0)

theorem diskPatch_read (j : Fin S.count) (z : branch i D.s v) :
    (S.diskPatch v h H' j).toProd z =
      (((S.main.chart j).toProd z.val).1,fun _ => D.w (S.g j) z.val 0) := by
  change ((S.prod j).d.symm (Slice.blocks n 1 (S.diskAxis v h j z)).1,
    (Slice.blocks n 1 (S.diskAxis v h j z)).2) = _
  rw [S.diskAxis_read]
  rfl

/-- The base patches, their indices and their representatives on the original
manifold are retained. Only the normal variable is now one-dimensional. -/
def diskCover :
    Cover (X := TopCat.of (branch i D.s v)) (AX := H'.atlas)
      (D.along (Z := TopCat.of (branch i D.s v)) (B := H'.atlas)
        (sliceLift H' i (h.mem_branch v)) H'.inclusionMap (fun _ => rfl)) n S.base where
  g := S.g
  sub j p hp := S.main.sub j p hp
  chart := S.diskPatch v h H'
  normal j p hp := by
    have hx : i.val.base p ∈ S.domain j := (S.domain_trace j p).mpr hp
    let y : branch i D.s v := ⟨i.val.base p,h.mem_branch v p⟩
    have ht : ∀ᶠ z in 𝓝 y, z.val ∈ S.domain j :=
      (continuous_subtypeVal.continuousAt (x := y)).eventually
        ((S.domain j).isOpen.eventually_mem hx)
    filter_upwards [ht] with z hz
    rw [S.diskPatch_read]
    funext l
    exact (first_eval (Z := TopCat.of (branch i D.s v)) (B := H'.atlas)
      H'.inclusionMap D.s (D.frame (S.g j)) (z := z) (S.in_frame j hz) l).symm

theorem diskCover_g (j : Fin S.count) : (S.diskCover v h H').g j = S.g j := rfl

theorem diskCover_base (j : Fin S.count) (z : branch i D.s v) :
    (((S.diskCover v h H').chart j).toProd z).1 = ((S.main.chart j).toProd z.val).1 :=
  congrArg Prod.fst (S.diskPatch_read v h H' j z)

end Selection

end KT3.CI
end
#print axioms KT3.CI.Selection.diskPatch
#print axioms KT3.CI.Selection.diskPatch_read
#print axioms KT3.CI.Selection.diskCover
#print axioms KT3.CI.Selection.diskCover_g
#print axioms KT3.CI.Selection.diskCover_base
