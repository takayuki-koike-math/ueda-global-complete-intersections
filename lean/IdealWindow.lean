import CoordinateNested
import AmbientIdeal
import AxisIdeal
import FlatExtensionNarrow

/-! # Adapted product coordinates around a point of the hypersurface -/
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

abbrev splitChart (n : ℕ) (c : OpenPartialHomeomorph X (H (n+1))) :=
  c.transHomeomorph (scalarBlocks n).toHomeomorph

/-- Both the ambient and the base chart extend beyond the closed coordinate sets.
The prescribed ambient neighborhood T can be a tube of any positive width. -/
structure LocalData (i : A.object ⟶ AX.object) (n : ℕ) (p : Y) (T : Opens X)
    {G : Opens X} (b : Descent.Frame (sheaf i) G) where
  c : OpenPartialHomeomorph X (H (n+1))
  d : OpenPartialHomeomorph Y (H n)
  ambient : AX.Admits ⟨n+1,c⟩
  axis : A.Admits ⟨n,d⟩
  center : c (i.val.base p) = 0
  last : ∀ x ∈ c.source, Atlas.extend (eqn b) x = Slice.last n 1 (c x) 0
  box : Window (show Y → X from i.val.base) p (0 : ℂ) (splitChart n c) d
    ((G : Set X) ∩ (T : Set X))

theorem data_at {q : ℕ} (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) (p : Y)
    (b : Descent.Frame (sheaf i) G) (hp : i.val.base p ∈ G)
    (ht : i.val.base p ∈ T) : Nonempty (LocalData i (q+1) p T b) := by
  obtain ⟨c,hc,hx,hsub,hzero,heq⟩ := ambient_source hi bx by' p b hp
  have hz : ∀ᶠ y in 𝓝 p, Slice.last (q+1) 1 (c (i.val.base y)) 0 = 0 := by
    filter_upwards [i.val.base.hom.continuous.continuousAt.eventually
      (c.open_source.eventually_mem hx)] with y hy
    exact (heq _ hy).symm.trans (IdealSequence.zero y (hsub hy) b)
  obtain ⟨d,hd,hy,hfirst⟩ := axisChart hi by' p c hc hx hz
  have hax : ∀ᶠ y in 𝓝 p, splitChart (q+1) c (i.val.base y) = (d y,0) := by
    filter_upwards [hfirst,hz] with y h₁ h₂ using Prod.ext h₁ h₂
  have hind : Topology.IsInducing (show Y → X from i.val.base) := hi.closed.isInducing
  obtain ⟨D⟩ := window (e := splitChart (q+1) c) hind hy hx
    (inter_mem (G.isOpen.mem_nhds hp) (T.isOpen.mem_nhds ht)) hax
  exact ⟨⟨c,d,hc,hd,hzero,heq,D⟩⟩

end KT3.LocalChoice
end
#print axioms KT3.LocalChoice.data_at
