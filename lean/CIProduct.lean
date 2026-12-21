import CoordinateNested
import AxisIdeal
import AmbientIdealCoordinates

/-! # Product charts adapted to transverse equations in arbitrary codimension

The common local representative of the sections is retained, without
changing the order of its components. The ambient neighborhood may be
prescribed before the construction.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI
open CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r : ℕ} {p : Y} {T : Opens X} {w : X → H r}

abbrev splitChart (n r : ℕ) (c : OpenPartialHomeomorph X (H (n+r))) :=
  c.transHomeomorph (Slice.blocks n r).toHomeomorph

structure Product (i : A.object ⟶ AX.object) (n r : ℕ) (p : Y)
    (T : Opens X) (w : X → H r) where
  c : OpenPartialHomeomorph X (H (n+r))
  d : OpenPartialHomeomorph Y (H n)
  ambient : AX.Admits ⟨n+r,c⟩
  axis : A.Admits ⟨n,d⟩
  center : c (i.val.base p) = 0
  sub : c.source ⊆ (T : Set X)
  last : ∀ x ∈ c.source, Slice.last n r (c x) = w x
  box : Window (show Y → X from i.val.base) p (0 : H r) (splitChart n r c) d (T : Set X)

theorem Product.trace [T2Space Y] (D : Product i n r p T w) {y : Y} (hy : y ∈ D.box.baseOpen) :
    i.val.base y ∈ D.c.source ∧ y ∈ D.d.source ∧
      Slice.blocks n r (D.c (i.val.base y)) = (D.d y,0) := by
  have hm : i.val.base y ∈ D.box.larger := D.box.closed_base (subset_closure hy)
  exact ⟨D.box.src hm,D.box.trace y hm⟩

theorem product_at (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (p : Y) (ht : i.val.base p ∈ T)
    (hw : ∀ a, AX.Good (fun x => w x a) (i.val.base p))
    (hz : ∀ᶠ y in 𝓝 p, w (i.val.base y) = 0)
    (hd : Function.Surjective (fderiv ℂ (w ∘ (bx.coord (i.val.base p)).symm)
      (bx.coord (i.val.base p) (i.val.base p)))) :
    Nonempty (Product i n r p T w) := by
  have h : AX.Good w (i.val.base p) := by
    apply (analyticAt_pi_iff (f := fun a z =>
      w ((AX.chart (i.val.base p)).e.symm z) a)).mpr
    exact hw
  obtain ⟨c,hc,hx,hsub,hzero,heq⟩ :=
    LocalChoice.vector_chart bx (T.isOpen.mem_nhds ht) h hz.self_of_nhds hd
  have hv : ∀ᶠ y in 𝓝 p, Slice.last n r (c (i.val.base y)) = 0 := by
    filter_upwards [i.val.base.hom.continuous.continuousAt.eventually
      (c.open_source.eventually_mem hx),hz] with y hy h'
    exact (heq _ hy).trans h'
  obtain ⟨d,ha,hy,haxis⟩ := LocalChoice.immersion_axis (ResidueStalks.immersion hi p)
    (by'.admitted p) (by'.mem p) hc hx hv
  have hax : ∀ᶠ y in 𝓝 p, splitChart n r c (i.val.base y) = (d y,0) := by
    filter_upwards [d.open_source.eventually_mem hy] with y hy'
    change Slice.blocks n r (c (i.val.base y)) = (d y,0)
    rw [(haxis y hy').2]
    exact (Slice.blocks n r).apply_symm_apply _
  have hind : Topology.IsInducing (show Y → X from i.val.base) := hi.closed.isInducing
  obtain ⟨D⟩ := window (e := splitChart n r c) hind hy hx (T.isOpen.mem_nhds ht) hax
  exact ⟨⟨c,d,hc,ha,hzero,hsub,heq,D⟩⟩

end KT3.CI
end
#print axioms KT3.CI.Product.trace
#print axioms KT3.CI.product_at
