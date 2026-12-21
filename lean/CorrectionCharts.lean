import ProductPoleOverlap
import NormalPicard
import Linearize

/-! # Testing finite inverse stages on all actual chart intersections -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

/-- The coefficient index records its chart as well as its argument. -/
abbrev Site (U : J → Opens Y) := Σ j, ↥(U j)

/-- Read a coefficient on the base of a point of the ambient chart.
The fallback value is only used outside the patch. -/
def site (hj : p ∈ U j) (x : X) : Site U :=
  ⟨j, if h : P.projectBase j x ∈ U j then ⟨P.projectBase j x,h⟩ else ⟨p,hj⟩⟩

theorem site_eq (hj : p ∈ U j) {x : X} (hx : x ∈ P.W j) :
    P.site hj x = ⟨j,P.projectBase j x,(P.project hx).1⟩ := by
  rw [site,dite_eq_left (P.project hx).1]

theorem site_axis (hj : p ∈ U j) {y : Y} (hy : y ∈ U j) :
    P.site hj (i.val.base y) = ⟨j,y,hy⟩ := by
  rw [site,P.retract hy,dite_eq_left hy]

def indexAt (j : J) (hk : p ∈ U k) (z : H (n+1)) : Site U :=
  P.site hk ((P.c j).symm z)

def variableAt (j k : J) (z : H (n+1)) := P.w k ((P.c j).symm z)

theorem variable_hol (hj : p ∈ U j) (hk : p ∈ U k) :
    AnalyticAt ℂ (P.variableAt j k) (P.z j p) :=
  (Atlas.good_iff (P.ambient j) (P.inside hj)).mp
    (Atlas.extend_good (eqn (P.frame k)) ((P.trace k p).mpr hk))

theorem variable_zero (hj : p ∈ U j) (hk : p ∈ U k) :
    P.variableAt j k (P.z j p) = 0 := by
  rw [variableAt,z,(P.c j).left_inv (P.inside hj)]
  exact IdealSequence.zero _ ((P.trace k p).mpr hk) _

def testingPair (hn : P.Normalized N) (hj : p ∈ U j) (hk : p ∈ U k) :
    ChartPair (H (n+1)) (Site U) where
  p := P.z j p
  left := P.indexAt j hj
  right := P.indexAt j hk
  w := P.variableAt j j
  wk := P.variableAt j k
  t := transition N j k p
  hw := P.variable_hol hj hj
  hw0 := P.variable_zero hj hj
  unit := point_norm _
  ratio := by
    have aj := (P.trace j p).mpr hj
    have ak := (P.trace k p).mpr hk
    refine ⟨P.factor j k ∘ (P.c j).symm,
      (Atlas.good_iff (P.ambient j) (P.inside hj)).mp
        (Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _ ⟨aj,ak⟩),?_,?_⟩
    · rw [Function.comp_apply,z,(P.c j).left_inv (P.inside hj),hn j k p hj hk]
      exact inv_ne_zero (norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero))
    · filter_upwards [((P.c j).tendsto_symm (P.inside hj)).eventually
        ((P.W j ⊓ P.W k).isOpen.eventually_mem
          (show i.val.base p ∈ P.W j ⊓ P.W k from ⟨aj,ak⟩))] with z hz
      exact (P.w_change j k _ hz).trans (mul_comm _ _)

def tests (hn : P.Normalized N) : Set (ChartPair (H (n+1)) (Site U)) :=
  {D | ∃ (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k), D = P.testingPair hn hj hk}

theorem tested (hn : P.Normalized N) (hj : p ∈ U j) (hk : p ∈ U k) :
    P.testingPair hn hj hk ∈ P.tests hn := ⟨j,k,p,hj,hk,rfl⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.site_eq
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.site_axis
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.variable_hol
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.variable_zero
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.testingPair
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.tested
