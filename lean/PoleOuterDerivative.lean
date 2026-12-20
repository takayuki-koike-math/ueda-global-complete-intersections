import PoleOuterGerm

/-! # Differential of the exterior test form and the ambient Serre density -/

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
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    [SecondCountableTopology X] [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover
variable [CompactSpace Y] [ConnectedSpace Y] (a : PoleForm hi bx by') (u : HolOne bx)
    {s : ℝ} (hs : 0 < s) (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    {x : X} (hx : x ∈ domain Q j)

/-- The local lift supplies the actual Dolbeault equation and the closed
test form to the real exterior derivative, before applying Stokes. -/
def outer_lift (he : s ≤ radius hi gx by' x) (hg : gx.Kahler) (w : dualCycle bx)
    (hw : (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
      SerreRestriction.derivative hi bx by' a) :
    letI := bx.charted
    letI := bx.real ∞
    LocalLift (active hi Q j hx) (antiCycle gx hg u).val w.val
      (coordinate (chosen bx j) (scalarForm (centers bx) (outer hi gx a u hs).val))
      (chosen bx j x) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have hn : x ∉ Set.range i.val.base := by
    rintro ⟨y,rfl⟩
    let D := metricTube hi gx by'
    change s ≤ D.radius (i.val.base y) at he
    rw [D.radius_image] at he
    exact hs.not_ge he
  let F := Q.frames hi hx.2
  let C := adaptedChart hi Q j hx
  exact C.kahlerLift hi hn gx hg u F.unitary
    (residueComplex hi bx by').incl F.e F.h F.r (F.inclusion (linear Q j x)) a w.val hw
    (outer_germ hi gx Q j hx a u hs he)

variable (hρ : s ≤ radius hi gx by' x)
    (hg : gx.Kahler) (w : dualCycle bx)
    (hw : (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
      SerreRestriction.derivative hi bx by' a)

include hρ hw in
theorem outer_d :
    letI := bx.charted
    letI := bx.real ∞
    let C := centers bx
    let D := active hi Q j hx
    coordinate (C.chart j) (scalarForm C
      (testDCLM C (CompactExhaustion.choice X) (outer hi gx a u hs)).val) (C.chart j x) =
        wedge (D.dual w.val) (D.anti (antiCycle gx hg u).val) := by
  let := bx.charted
  let := bx.real ∞
  intro C D
  let ξ := outer hi gx a u hs
  have hd : coordinate (C.chart j) (scalarForm C
      (testDCLM C (CompactExhaustion.choice X) ξ).val) (C.chart j x) =
      extDeriv (coordinate (chosen bx j) (scalarForm C ξ.val)) (chosen bx j x) :=
    smoothD_coordinate C ξ.val j ((C.chart j).map_source hx.1)
  let L := outer_lift hi gx a u hs Q j hx hρ hg w hw
  obtain ⟨b,hb,eb⟩ := L.hol
  obtain ⟨t,ht,et⟩ := L.top
  have hz : left (dc L.f (chosen bx j x)) (L.κ (chosen bx j x)) = 0 := by
    rw [eb,et]
    exact readAlt_top D.L ht hb
  refine hd.trans ?_
  exact L.germ.extDeriv_eq.trans ((polar_product L.regular L.df L.dκ L.dβ L.closed hz L.lifted).trans
    (congrArg (wedge (D.dual w.val)) L.test))

include hρ hw in
theorem outer_density :
    letI := bx.charted
    letI := bx.real ∞
    let C := centers bx
    let D := active hi Q j hx
    D.jac gx (coordinate (C.chart j) (scalarForm C
      (testDCLM C (CompactExhaustion.choice X) (outer hi gx a u hs)).val) (C.chart j x)) =
        Serre.Excision.density (E := line AX) gx (antiCycle gx hg u).val w.val x := by
  let := bx.charted
  let := bx.real ∞
  intro C D
  rw [outer_d hi gx a u hs Q j hx hρ hg w hw]
  exact D.density gx _ _

end PoleChart
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PoleChart.outer_lift
#print axioms KT3.SerreRestriction.PoleChart.outer_d
#print axioms KT3.SerreRestriction.PoleChart.outer_density