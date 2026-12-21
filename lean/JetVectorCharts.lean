import JetVectorType

/-! # Holomorphic changes of product coordinates and the overlap error -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}



def chartChange (A : Atlas Y) (p : Y)
    (b : Y × (ι → ℂ) → Y) (n : Y × (ι → ℂ) → (ι → ℂ)) :=
  let c := (A.chart p).e
  fun z : ComplexTangent.H (A.chart p).dim × (ι → ℂ) =>
    (c (b (c.symm z.1,z.2)),n (c.symm z.1,z.2))

/-- The base coordinate may depend on the normal variable. -/
structure HolChanges (A : Atlas Y) (B : Coordinates N ι) : Prop where
  base_zero : ∀ j k p, p ∈ U j → p ∈ U k → B.base j k (p,0) = p
  normal_zero : ∀ j k p, p ∈ U j → p ∈ U k → B.normal j k (p,0) = 0
  analytic : ∀ j k p, p ∈ U j → p ∈ U k →
    AnalyticAt ℂ (chartChange A p (B.base j k) (B.normal j k)) ((A.chart p).e p,0)

variable {B : Coordinates N ι} {u : System J ι Y}

theorem defect_regular (hB : HolChanges A B) (hu : ∀ j, Tangent A (U j) (u j))
    (hj : p ∈ U j) (hk : p ∈ U k) :
    Regular A (fun y z => defect B u j k p (y,z)) p := by
  let c := (A.chart p).e
  let T := chartChange A p (B.base j k) (B.normal j k)
  have hp : p ∈ c.source := A.mem p
  have ht : AnalyticAt ℂ T (c p,0) := hB.analytic j k p hj hk
  have he : T (c p,0) = (c p,0) := by
    simp only [T,chartChange,c,c.left_inv hp,hB.base_zero j k p hj hk,
      hB.normal_zero j k p hj hk]
  have ha : AnalyticAt ℂ (localMap A p (u k)) (c p,0) := (hu k p hk).1
  have hb : AnalyticAt ℂ (localMap A p (u j)) (c p,0) := (hu j p hj).1
  have hconst : AnalyticAt ℂ (fun _ : ComplexTangent.H (A.chart p).dim × (ι → ℂ) =>
      transition N j k p) (c p,0) := analyticAt_const
  have hd : AnalyticAt ℂ (fun z =>
      transition N j k p • localMap A p (u k) (T z) - localMap A p (u j) z) (c p,0) :=
    (hconst.smul (ha.comp_of_eq ht he)).sub hb
  have hsrc : Tendsto
      (fun z : ComplexTangent.H (A.chart p).dim × (ι → ℂ) => (c.symm z.1,z.2))
      (𝓝 (c p,0)) (𝓝 (p,0)) :=
    ((c.tendsto_symm hp).comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  have hm : Tendsto
      (fun z : ComplexTangent.H (A.chart p).dim × (ι → ℂ) => B.base j k (c.symm z.1,z.2))
      (𝓝 (c p,0)) (𝓝 p) :=
    continuousAt_fst.tendsto.comp ((B.along j k p hj hk).comp hsrc)
  apply hd.congr
  filter_upwards [hm.eventually (c.open_source.eventually_mem hp)] with z hz
  change transition N j k p • u k (c.symm (c (B.base j k (c.symm z.1,z.2))))
    (B.normal j k (c.symm z.1,z.2)) - u j (c.symm z.1) z.2 = _
  rw [c.left_inv hz]
  rfl

end
end KT3.VectorJet

#print axioms KT3.VectorJet.defect_regular
