import PanelSphere

/-! # Common neighbourhoods for all compact panels meeting a base point -/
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
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


def focus (y : Y) (l : Fin P.C.count) : Fin F.count :=
  if y ∈ (P.panel l).K then (P.panel l).a else (P.atBase y).a

def patchU (y : Y) : Set Y :=
  ⋂ l, F.S (P.focus y l) ∩ {z | z ∈ (P.panel l).K → y ∈ (P.panel l).K}

theorem patchU_mem (y : Y) : P.patchU y ∈ 𝓝 y := by
  have he : Topology.IsEmbedding (fun z : Y => (show X from i.val.base z)) := hi.closed.toIsEmbedding
  let : T2Space Y := he.t2Space
  apply Filter.iInter_mem.mpr
  intro l
  apply inter_mem
  · apply (F.selection.opened _).mem_nhds
    unfold focus
    split_ifs with h
    · exact (P.panel l).onPanel.mem ⟨y,h⟩
    · exact (P.atBase y).onPanel.mem (P.lift y)
  · by_cases hy : y ∈ (P.panel l).K
    · exact Filter.Eventually.of_forall fun _ _ => hy
    · filter_upwards [(P.panel l).compact.isClosed.isOpen_compl.mem_nhds hy] with z hz h
      exact (hz h).elim

theorem focus_sub (y : Y) (l : Fin P.C.count) : P.patchU y ⊆ F.S (P.focus y l) :=
  fun _ hz => (Set.mem_iInter.mp hz l).1

theorem focus_eq {y z : Y} (hz : z ∈ P.patchU y) {l : Fin P.C.count} (hl : P.C.first z = l) :
    P.focus y l = (P.atBase z).a := by
  subst l
  exact ite_eq_left ((Set.mem_iInter.mp hz _).2 (P.subset _ rfl))

def faceIndex (p : Y × ℝ) : chartIndex bx := (P.atBase p.1).j

def unsigned (s : ℝ) (p : Y × ℝ) : Fin (2*(q+1)+1) → H (q+1+1) :=
  let B := P.atBase p.1
  let u := (P.lift p.1,s • dir p.2)
  Matrix.vecCons (s • B.D.vertical u (Complex.I * dir p.2)) (B.D.h u)

theorem faceSource (hs : 0 ≤ s) (hr : s < P.radius) (p : Y × ℝ) :
    letI := bx.charted
    P.param s p ∈ ((centers bx).chart (P.faceIndex p)).source :=
  (P.param_domain hs hr p).1.1

theorem param_selected (s : ℝ) (p : Y × ℝ) :
    P.param s p = sphere gx by' (F.V (P.atBase p.1).a) s p := by
  unfold param
  rw [(P.atBase p.1).onPanel.points]
  rfl

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.patchU_mem
#print axioms KT3.SerreRestriction.NormalCover.Panels.focus_eq
#print axioms KT3.SerreRestriction.NormalCover.Panels.faceSource
#print axioms KT3.SerreRestriction.NormalCover.Panels.param_selected
