import CorrectionCharts

/-! # Recovering holomorphic functions on the base from all diagonal tests -/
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

/-- Extend a chart-indexed function by zero off its open set. -/
def readBase (a : Site U → ℂ) (j : J) (p : Y) : ℂ :=
  if h : p ∈ U j then a ⟨j,p,h⟩ else 0

theorem read_site (a : Site U → ℂ) (hj : p ∈ U j) {x : X} (hx : x ∈ P.W j) :
    readBase a j (P.projectBase j x) = a (P.site hj x) := by
  rw [readBase,dite_eq_left (P.project hx).1,P.site_eq hj hx]

theorem from_diagonal (a : Site U → ℂ) (hj : p ∈ U j)
    (ha : AnalyticAt ℂ (fun z => a (P.indexAt j hj z)) (P.z j p)) :
    A.Good (readBase a j) p := by
  have hg : AX.Good (fun x => a (P.site hj x)) (i.val.base p) :=
    (Atlas.good_iff (P.ambient j) (P.inside hj)).mpr ha
  apply (hg.comp (Atlas.regular_of_morphism i p)).congr
  filter_upwards [(U j).isOpen.eventually_mem hj] with y hy
  rw [Function.comp_apply,P.site_axis hj hy,readBase,dite_eq_left (show y ∈ U j from hy)]

theorem at_chart (a : Site U → ℂ) (hk : p ∈ U k)
    (ha : Hol A U (readBase a)) {z : H (n+1)} (hz : z ∈ (P.c j).target)
    (hx : (P.c j).symm z ∈ P.W k) :
    AnalyticAt ℂ (fun t => a (P.indexAt j hk t)) z := by
  have hr := P.regular hx
  have hg := (ha k _ (P.project hx).1).comp hr
  have h : AX.Good (fun x => a (P.site hk x)) ((P.c j).symm z) := by
    apply hg.congr
    filter_upwards [(P.W k).isOpen.eventually_mem hx] with x h
    exact P.read_site a hk h
  have e := (Atlas.good_iff (P.ambient j) ((P.c j).map_target hz)).mp h
  change AnalyticAt ℂ _ (P.c j ((P.c j).symm z)) at e
  rw [(P.c j).right_inv hz] at e
  exact e

theorem regular_family (f : Site U → ℕ → ℂ) (hj : p ∈ U j) (hk : p ∈ U k)
    (hf : ∀ m, Hol A U (readBase (fun y => f y (m+1)))) :
    RegularFamily (P.z j p) (P.indexAt j hk) f := by
  have hx := P.inside hj
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp (inter_mem
    ((P.c j).open_target.mem_nhds ((P.c j).map_source hx))
    (((P.c j).tendsto_symm hx) ((P.W k).isOpen.mem_nhds ((P.trace k p).mpr hk))))
  exact ⟨V,ho,hp,fun m z hz =>
    P.at_chart (fun y => f y (m+1)) hk (hf m) (hV hz).1 (hV hz).2⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.read_site
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.from_diagonal
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.at_chart
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.regular_family
