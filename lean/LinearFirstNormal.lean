import CIAtlasChanges

/-! # The first vanishing coordinate and the remaining normal directions -/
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
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r : ℕ} {J : Type} {U : J → Opens Y}
    {D : LineAtlas i (r+1)} {j k : J} {p : Y}

namespace Cover
variable (P : Cover D n U)

/-- On the hypersurface where the first coordinate vanishes, the
remaining normal coordinates change to first order by a single phase. -/
def FirstFlag : Prop :=
  ∀ j k p, p ∈ U j → p ∈ U k →
    (∀ᶠ q in 𝓝 (p,(0 : H (r+1))), (P.swap j k q).2 0 = 0 ↔ q.2 0 = 0) ∧
    ‖(transition P.N j k p)⁻¹‖ = 1 ∧
    HasFDerivAt (fun v : H r => fun l : Fin r => (P.swap j k (p,Fin.cons 0 v)).2 l.succ)
      ((transition P.N j k p)⁻¹ • ContinuousLinearMap.id ℂ (H r)) 0

theorem first_hyperplane (hj : p ∈ U j) (hk : p ∈ U k) :
    ∀ᶠ q in 𝓝 (p,(0 : H (r+1))), (P.swap j k q).2 0 = 0 ↔ q.2 0 = 0 := by
  have hn : D.factor (P.g k) (P.g j) (i.val.base p) ≠ 0 :=
    D.t_ne (P.sub k p hk) (P.sub j p hj)
  have hc := (D.factor_good (P.sub k p hk) (P.sub j p hj)).continuousAt
  filter_upwards [P.normal_swap hj hk,
    ((P.chart j).from_tendsto hj).eventually (hc.eventually_ne hn)] with q h hq
  rw [h,Pi.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right hq]

theorem first_normal_derivative (hj : p ∈ U j) (hk : p ∈ U k) :
    HasFDerivAt (fun v : H r => fun l : Fin r => (P.swap j k (p,Fin.cons 0 v)).2 l.succ)
      ((transition P.N j k p)⁻¹ • ContinuousLinearMap.id ℂ (H r)) 0 := by
  let L : H r →L[ℂ] H (r+1) := LinearMap.toContinuousLinearMap {
    toFun := fun v => Fin.cons 0 v
    map_add' := by
      intro v w
      funext l
      cases l using Fin.cases <;> simp
    map_smul' := by
      intro c v
      funext l
      cases l using Fin.cases <;> simp }
  let R : H (r+1) →L[ℂ] H r := ContinuousLinearMap.pi (fun l => ContinuousLinearMap.proj l.succ)
  have h : HasFDerivAt (fun v => (P.swap j k (p,v)).2)
      ((transition P.N j k p)⁻¹ • ContinuousLinearMap.id ℂ (H (r+1))) (L 0) := by
    rw [map_zero]
    exact P.normal_derivative hj hk
  have hh := R.hasFDerivAt.comp 0 (h.comp 0 L.hasFDerivAt)
  have he : R.comp (((transition P.N j k p)⁻¹ • ContinuousLinearMap.id ℂ (H (r+1))).comp L) =
      (transition P.N j k p)⁻¹ • ContinuousLinearMap.id ℂ (H r) := by
    ext v l
    change (transition P.N j k p)⁻¹ * (Fin.cons (α := fun _ => ℂ) 0 v) l.succ =
      (transition P.N j k p)⁻¹ * v l
    rw [Fin.cons_succ]
  rw [he] at hh
  exact hh

theorem first_flag : P.FirstFlag := by
  intro j k p hj hk
  refine ⟨P.first_hyperplane hj hk,?_,P.first_normal_derivative hj hk⟩
  rw [norm_inv,transition,point_norm,inv_one]

end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.first_hyperplane
#print axioms KT3.CI.Cover.first_normal_derivative
#print axioms KT3.CI.Cover.first_flag
