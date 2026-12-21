import IdealWindow
import FlatIdeal
import FlatIdealRestrict
import AxisIdealOrder

/-! # Simultaneous selection on the compact hypersurface -/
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

open AnalyticGeometry.Potentials.FlatLines LaurentFamily

structure Selection (i : A.object ⟶ AX.object) (n : ℕ) (T : Opens X) where
  G : Y → Opens X
  frame : ∀ y, Descent.Frame (sheaf i) (G y)
  unit : ∀ p q y, i.val.base y ∈ G p → i.val.base y ∈ G q →
    ‖LinePull.coeffAt frame p q (i.val.base y)‖ = 1
  m : ℕ
  g : Fin m → Y
  distinct : Function.Injective g
  localData : ∀ j, LocalData i n (g j) T (frame (g j))
  R : ℝ
  pos : 0 < R
  smaller : ∀ j, R < (localData j).box.r
  full : ∀ y, ∃ j, y ∈ (localData j).box.inner

theorem select [CompactSpace X] [T2Space X] {q : ℕ} (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    (hf : HasFlatStructure (normalLine hi bx by')) (ht : ∀ y, i.val.base y ∈ T) :
    Nonempty (Selection i (q+1) T) := by
  let : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
    from hi.closed).compactSpace
  obtain ⟨G,a,hg,hu⟩ := FlatIdeal.choose hi bx by' hf
  let D := fun y => (data_at hi bx by' y (a y) (hg y) (ht y)).some
  obtain ⟨m,g,R,hR,hs,hc,hin⟩ := finite_selection (fun y => (D y).box.inner)
    (fun y => (D y).box.center_inner) (fun y => (D y).box.r) (fun y => (D y).box.pos)
  exact ⟨⟨G,a,hu,m,g,hin,fun j => D (g j),R,hR,hs,hc⟩⟩

namespace Selection
variable (D : Selection i n T)

abbrev U (j : Fin D.m) := (D.localData j).box.baseOpen
abbrev inner (j : Fin D.m) := (D.localData j).box.inner
abbrev W (j : Fin D.m) := (D.localData j).box.outer (D.smaller j).le
abbrev larger (j : Fin D.m) := (D.localData j).box.larger

theorem cover_inner : iSup D.inner = ⊤ := by
  apply top_unique
  exact fun y _ => Opens.mem_iSup.mpr (D.full y)

theorem contains (j : Fin D.m) : D.g j ∈ D.U j :=
  ((D.localData j).box.base_mem _).mpr
    ⟨(D.localData j).box.center,Metric.mem_ball_self (D.localData j).box.pos⟩

theorem small (j : Fin D.m) : D.W j ≤ D.larger j :=
  (D.localData j).box.outer_le (D.smaller j).le

theorem included (j : Fin D.m) : D.larger j ≤ D.G (D.g j) :=
  fun _ h => ((D.localData j).box.sub h).1

theorem inside : iSup D.W ≤ T :=
  iSup_le fun j _ h => ((D.localData j).box.sub (D.small j h)).2

theorem cover [T2Space Y] : iSup D.U = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨j,h⟩ := D.full y
  exact Opens.mem_iSup.mpr ⟨j,(D.localData j).box.closed_inner (subset_closure h)⟩

end Selection

end KT3.LocalChoice
end
#print axioms KT3.LocalChoice.select
#print axioms KT3.LocalChoice.Selection.cover_inner
#print axioms KT3.LocalChoice.Selection.inside
#print axioms KT3.LocalChoice.Selection.cover
