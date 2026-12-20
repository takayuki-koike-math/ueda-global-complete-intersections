import MetricPole
import PoleProductContinuity

/-! # A continuous realization of the boundary coefficient on one integration chart -/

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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open LaurentFamily
variable (gy : Fundamental.Metric by') (u : HolOne bx) (a : PoleForm hi bx by')
    {P : Normal.Patch Y (q+1)} {t : ℝ}
    (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y) (hp : 0 < t) (hr : t < bound hi gx by')


open ANNS.ChartTangentMaps

open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


namespace MovingChart

variable (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)

/-- Work in a fixed adapted integration chart. Outside its common domain
with the holomorphic residue chart the value is unused. -/
def domain : Set X := by
  letI := bx.charted
  exact ((centers bx).chart j).source ∩ (Q.U : Set X)

def linear (x : X) : H (q+1+1) ≃L[ℝ] H (q+1+1) := by
  letI := bx.charted
  letI := bx.real ∞
  let c := (centers bx).chart j
  exact if hx : x ∈ domain Q j then changeEquiv c (bx.coord Q.q)
      ((centers bx).modelCover.chart_smooth j)
      (IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q)))
      (c.map_source hx.1)
      (Set.mem_of_eq_of_mem (c.left_inv hx.1) (Q.sourceX hx.2))
    else ContinuousLinearEquiv.refl ℝ _

omit [SecondCountableTopology X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem linear_continuousOn :
    ContinuousOn (fun x => (linear Q j x).toContinuousLinearMap) (domain Q j) := by
  let := bx.charted
  let := bx.real ∞
  let c := (centers bx).chart j
  let d := bx.coord Q.q
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1+1)) ∞ X :=
    IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q))
  have ht := ANNS.SmoothChartLocalLp.transition_smooth c d
    ((centers bx).modelCover.chart_smooth j) hd
  have hf := (ht.fderiv_of_isOpen (c.symm.trans d).open_source (m := ∞) (by simp)).continuousOn
  have hc : ContinuousOn c (domain Q j) := c.continuousOn.mono (fun _ hx => hx.1)
  have hm : Set.MapsTo c (domain Q j) (c.symm.trans d).source :=
    fun x hx => ⟨c.map_source hx.1,show c.symm (c x) ∈ d.source from
      Set.mem_of_eq_of_mem (c.left_inv hx.1) (Q.sourceX hx.2)⟩
  refine (hf.comp hc hm).congr ?_
  intro x hx
  change (linear Q j x).toContinuousLinearMap = fderiv ℝ (d ∘ c.symm) (c x)
  rw [linear,dite_eq_left hx]
  exact (changeEquiv_eq c d ((centers bx).modelCover.chart_smooth j) hd
    (c.map_source hx.1) (hm hx).2).symm

variable {Z : Type} [TopologicalSpace Z] {s : Set Z} {f : Z → X}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem products_continuousOn (u : HolOne bx)
    (hf : ContinuousOn f s) (hm : Set.MapsTo f s (domain Q j))
    (ht : ∀ z ∈ s, Q.gradient (f z) Q.w ≠ 0)
    {β : Z → Form (H (q+1+1)) 1} (hb : ContinuousOn β s) :
    ContinuousOn (fun z => Q.differential (f z) (linear Q j (f z))) s ∧
    ContinuousOn (fun z => wedge (Q.divided hi (f z) (linear Q j (f z)) a)
      (Q.ambientAnti (f z) (linear Q j (f z)) u)) s ∧
    ContinuousOn (fun z => left (β z) (Q.divided hi (f z) (linear Q j (f z)) a)) s := by
  have hq : Set.MapsTo f s Q.U := fun _ hz => (hm hz).2
  have hl : ContinuousOn (fun z => (linear Q j (f z)).toContinuousLinearMap) s :=
    (linear_continuousOn Q j).comp hf hm
  exact ⟨Q.differential_continuousOn hf hq hl,
    Q.exterior_continuousOn hi a hf hq hl ht u,
    Q.interior_continuousOn hi a hf hq hl ht hb⟩

end MovingChart

namespace MetricRead
variable {hi gx gy U hU hp hr}
    (R : MetricRead hi gx gy U hU hp hr P) (y : Y) (l : ℝ)
    (Q : ResidueStalks.Patch i bx by')
    (hm : sphere gx by' R.V t (y,l) ∈ Q.U)
    (ht : Q.gradient (sphere gx by' R.V t (y,l)) Q.w ≠ 0)


include hm in
omit [SecondCountableTopology X] [T2Space Y] in
theorem shift_eq :
    R.shift y l Q hm = MovingChart.linear Q (R.j y l) (sphere gx by' R.V t (y,l)) := by
  have hx : sphere gx by' R.V t (y,l) ∈ MovingChart.domain Q (R.j y l) :=
    ⟨R.sphere_source y l,hm⟩
  rw [MovingChart.linear,dite_eq_left hx]
  rfl

end MetricRead
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.MovingChart.linear_continuousOn
#print axioms KT3.SerreRestriction.MovingChart.products_continuousOn
#print axioms KT3.SerreRestriction.MetricRead.shift_eq
