import ProductChanges

/-! # The coordinate data for the vanishing argument from the same product charts -/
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

namespace ProductCover
variable (P : ProductCover i O n)
open DivisorSystem

def charts : Primitive.Charts J (H (n+1)) where
  Y j := P.z j '' (O j : Set Y)
  w _ := normalCoord n
  hol _ _ _ := (normalCoord n).analyticAt _
  zero := by
    rintro j _ ⟨p,hp,rfl⟩
    exact P.on_axis hp
  dense _ z _ := dense z
  overlap j k := P.z j '' ((O j : Set Y) ∩ O k)
  change := P.change
  ratio j k := P.factor j k ∘ (P.c j).symm
  left := by
    rintro j k _ ⟨p,hp,rfl⟩
    exact ⟨p,hp.1,rfl⟩
  right := by
    rintro j k _ ⟨p,hp,rfl⟩
    exact ⟨p,hp.2,(P.change_eq k hp.1).symm⟩
  coord := by
    rintro j k _ ⟨p,hp,rfl⟩
    exact (P.change_at hp.1 hp.2).continuousAt
  cont := by
    rintro j k _ ⟨p,hp,rfl⟩
    have hv : AX.Good (P.factor j k) (i.val.base p) :=
      Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _
        ⟨(P.trace j p).mpr hp.1,(P.trace k p).mpr hp.2⟩
    apply ContinuousAt.comp _ ((P.c j).symm.continuousAt ((P.c j).map_source (P.inside hp.1)))
    rw [(P.c j).left_inv (P.inside hp.1)]
    exact hv.continuousAt
  compare := by
    rintro j k _ ⟨p,hp,rfl⟩
    exact P.compare hp.1 hp.2

include hi in
theorem chart_axis (j : J) (z : H (n+1)) (hz : z ∈ P.charts.Y j) :
    ∀ᶠ v in 𝓝 z, P.charts.w j v = Slice.last n 1 v 0 ∧
      (Slice.last n 1 v = 0 → v ∈ P.charts.Y j) := by
  obtain ⟨p,hp,rfl⟩ := hz
  filter_upwards [((P.c j).tendsto_symm (P.inside hp)).eventually
      ((P.W j).isOpen.eventually_mem ((P.trace j p).mpr hp)),
    (P.c j).open_target.eventually_mem ((P.c j).map_source (P.inside hp))] with v hv ht
  refine ⟨rfl,fun h => ?_⟩
  have he := P.last j _ hv
  rw [(P.c j).right_inv ht,h] at he
  obtain ⟨y,hy⟩ := (eqn_zero_iff hi (P.frame j) hv).mp he
  exact ⟨y,(P.trace j y).mp (hy.symm ▸ hv),
    (congrArg (P.c j) hy).trans ((P.c j).right_inv ht)⟩

def Normalized (N : Edges O Torus) : Prop :=
  ∀ j k p, p ∈ O j → p ∈ O k → P.factor j k (i.val.base p) = (transition N j k p)⁻¹

def coordinates (h : P.Normalized N) : Primitive.Coordinates P.charts A O N where
  z := P.z
  inside j p hp := ⟨p,hp,rfl⟩
  onto _ _ hv := hv
  analytic j p hp := ((Atlas.coordinates (A.admits_chart p) (P.ambient j) (A.mem p)
    (P.inside hp)).mp (Atlas.regular_of_morphism i p)).2
  overlap _ _ p hp hk := ⟨p,⟨hp,hk⟩,rfl⟩
  change _ k _ hp _ := P.change_eq k hp
  normal := by
    intro j k p hp hk
    change P.factor j k ((P.c j).symm (P.c j (i.val.base p))) = _
    rw [(P.c j).left_inv (P.inside hp)]
    exact h j k p hp hk

end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.charts
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.chart_axis
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.coordinates
