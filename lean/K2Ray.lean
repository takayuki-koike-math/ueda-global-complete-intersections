import K2RayTrunc
import K2Slots

/-! # Scalar overlap estimate for the inverse polynomials in each direction -/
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

open ANNS.ChapterIII.ComplexTangent KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ} {D : LineAtlas i (r+1)}
    {J : Type} {U : J → Opens Y} {j k : J} {p : Y}
    {F : Coefficients U (Fin (r+1))}

open K2

theorem Cover.k2_ray (P : Cover D n U) (hf : Formal A P.changes.coordinates F)
    (hr : ∀ j p, p ∈ U j → ∀ d (w : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) w = c • w)
    (v : H r) (d : ℕ) (hj : p ∈ U j) (hk : p ∈ U k) :
    let t := transition P.N j k p
    let x := fun s : ℂ => (P.chart j).fromProd (p,s • ray v)
    let y := fun s : ℂ => ((P.chart k).toProd (x s)).1
    let b := fun s : ℂ => D.factor (P.g k) (P.g j) (x s)
    let Z := seriesPoly (slot F v j p) (d+2)
    (fun z : ℂ => b (Z.eval z) * Z.eval z -
      (seriesPoly (slot F v k (y (Z.eval z))) (d+2)).eval (t⁻¹ * z))
      =O[𝓝 0] (fun z => z^(d+2+1)) := by
  intro t x y b Z
  refine (P.k2_ray_trunc hf hr v (d+1) hj hk).congr' ?_ EventuallyEq.rfl
  filter_upwards with z
  unfold Z
  rw [slot_eval,slot_eval]

end
end KT3.CI
#print axioms KT3.CI.Cover.k2_ray
