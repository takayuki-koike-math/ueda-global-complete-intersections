import CIAtlas
import JetTransportExtend

/-! # The common scalar ratio and the actual changes in a complete intersection -/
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

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


namespace Cover
variable (P : Cover D n U)

theorem normal_derivative (hj : p ∈ U j) (hk : p ∈ U k) :
    HasFDerivAt (fun v => (P.swap j k (p,v)).2)
      ((transition P.N j k p)⁻¹ • ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0 := by
  let f := fun v : Fin r → ℂ => D.factor (P.g k) (P.g j) ((P.chart j).fromProd (p,v))
  have ha : AnalyticAt ℂ f 0 := (P.chart j).pull_fiber hj
    (D.factor_good (P.sub k p hk) (P.sub j p hj))
  have he : f 0 = (transition P.N j k p)⁻¹ := by
    unfold f
    rw [(P.chart j).from_zero hj,P.read hj hk,← D.t_inv (P.sub j p hj) (P.sub k p hk)]
    rfl
  have h := ha.differentiableAt.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℂ) (0 : Fin r → ℂ))
  have hg : HasFDerivAt (fun v => f v • v)
      ((transition P.N j k p)⁻¹ • ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0 := by
    rw [← he]
    simpa using h
  have ht : Tendsto (fun v : Fin r → ℂ => (p,v)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hg.congr_of_eventuallyEq (ht.eventually (P.normal_swap hj hk))

def changes : HolomorphicCoordinates A P.N (Fin r) where
  base j k q := (P.swap j k q).1
  normal j k q := (P.swap j k q).2
  base_zero _ _ _ hj hk := congrArg Prod.fst (P.swap_zero hj hk)
  normal_zero _ _ _ hj hk := congrArg Prod.snd (P.swap_zero hj hk)
  in_chart j k _ hj hk := (P.chart j).in_chart (P.chart k) hj hk
  analytic j k _ hj hk := (P.chart j).analytic (P.chart k) hj hk
  derivative _ _ _ hj hk := P.normal_derivative hj hk

theorem coherent (cov : iSup U = ⊤) : Coherent P.changes :=
  ⟨D.closed P.g P.sub cov, fun _ _ l _ hj hk _ => P.swap_comp hj hk l⟩

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.normal_derivative
#print axioms KT3.CI.Cover.changes
#print axioms KT3.CI.Cover.coherent
