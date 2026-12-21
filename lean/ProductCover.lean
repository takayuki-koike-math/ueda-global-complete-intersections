import DivisorSystem
import RealPotentialAdmissible
import CotangentCharts

/-! # Base projection from adapted holomorphic product coordinates -/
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
set_option maxHeartbeats 1250000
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

structure ProductCover (i : A.object ⟶ AX.object) (O : J → Opens Y) (n : ℕ) where
  W : J → Opens X
  frame : ∀ j, Descent.Frame (sheaf i) (W j)
  c : J → OpenPartialHomeomorph X (H (n+1))
  d : J → OpenPartialHomeomorph Y (H n)
  ambient : ∀ j, AX.Admits ⟨n+1,c j⟩
  axis : ∀ j, A.Admits ⟨n,d j⟩
  src : ∀ j, (W j : Set X) ⊆ (c j).source
  sub : ∀ j, (O j : Set Y) ⊆ (d j).source
  trace : ∀ j p, i.val.base p ∈ W j ↔ p ∈ O j
  last : ∀ j x, x ∈ W j → Atlas.extend (eqn (frame j)) x = Slice.last n 1 (c j x) 0
  first : ∀ j p, p ∈ O j → (Slice.blocks n 1 (c j (i.val.base p))).1 = d j p
  projects : ∀ j x, x ∈ W j → (Slice.blocks n 1 (c j x)).1 ∈ d j '' (O j : Set Y)

namespace ProductCover
variable (P : ProductCover i O n)

def projectBase (j : J) (x : X) := (P.d j).symm ((Slice.blocks n 1 (P.c j x)).1)

theorem project {j : J} (hx : x ∈ P.W j) :
    P.projectBase j x ∈ O j ∧ P.d j (P.projectBase j x) = (Slice.blocks n 1 (P.c j x)).1 := by
  obtain ⟨p,hp,he⟩ := P.projects j x hx
  unfold projectBase
  rw [← he,(P.d j).left_inv (P.sub j hp)]
  exact ⟨hp,rfl⟩

theorem retract {j : J} {p : Y} (hp : p ∈ O j) : P.projectBase j (i.val.base p) = p := by
  rw [projectBase,P.first j p hp,(P.d j).left_inv (P.sub j hp)]

theorem regular {j : J} (hx : x ∈ P.W j) : AX.RegularAt A (P.projectBase j) x := by
  have h := P.src j hx
  have ht : (Slice.blocks n 1 (P.c j x)).1 ∈ (P.d j).target := by
    rw [← (P.project hx).2]
    exact (P.d j).map_source (P.sub j (P.project hx).1)
  apply (Atlas.coordinates (P.ambient j) (P.axis j) h (P.sub j (P.project hx).1)).mpr
  let L := (ContinuousLinearMap.fst ℂ (H n) (H 1)).comp (Slice.blocks n 1).toContinuousLinearMap
  have hL : ContinuousAt (L ∘ P.c j) x := L.continuous.continuousAt.comp ((P.c j).continuousAt h)
  refine ⟨ContinuousAt.comp (f := L ∘ P.c j) ((P.d j).symm.continuousAt ht) hL,?_⟩
  apply (L.analyticAt (P.c j x)).congr
  filter_upwards [((P.c j).tendsto_symm h).eventually ((P.W j).isOpen.eventually_mem hx),
    (P.c j).open_target.eventually_mem ((P.c j).map_source h)] with y hy ht'
  exact ((P.project hy).2.trans (congrArg (fun z => (Slice.blocks n 1 z).1)
    ((P.c j).right_inv ht'))).symm

def system (F : LaurentFamily A O Q) : DivisorSystem i O where
  W := P.W
  frame := P.frame
  base := P.projectBase
  hol := fun _ _ hx => P.regular hx
  maps := fun _ _ hx => (P.project hx).1
  cover := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨j,hj⟩ := F.full p
    exact mem_iUnion.mpr ⟨j,(P.trace j p).mpr (F.sub j hj)⟩
  trace := fun j p => (P.trace j p).mp

theorem admissible (by' : A.Pure (q+1)) (P : ProductCover i O (q+1)) (j : J)
    (hc : Convex ℝ (P.d j '' (O j : Set Y))) (hne : (O j : Set Y).Nonempty) :
    Potential.Admissible by' (O j) := by
  let := by'.charted
  let := by'.real ∞
  exact ⟨P.d j,IsManifold.subset_maximalAtlas (by'.mem_atlas.mpr (P.axis j)),P.sub j,hc,hne⟩

end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.project
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.retract
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.regular
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.system
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.admissible
