import K2Overlap
import SliceRadialBounds

/-! # Restricting the inverse overlap estimate to a fixed normal line -/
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

namespace Cover
variable (P : Cover D n U)

theorem k2_truncated_ray
    (hr : ∀ j p, p ∈ U j → ∀ d (w : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) w = c • w)
    (hj : p ∈ U j) (v : H r) (m : ℕ) (z : ℂ) :
    truncated F m j p (z • ray v) = truncated F m j p (z • ray v) 0 • ray v := by
  unfold truncated
  induction m with
  | zero => funext l; simp [part_apply]
  | succ d ih =>
    obtain ⟨a,ha⟩ := hr j p hj d (z • ray v)
    rw [part_succ,ha,smul_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ray_zero,mul_one,add_smul]
    exact congrArg (· + (a * z) • ray v) ih

theorem k2_ray_trunc (hf : Formal A P.changes.coordinates F)
    (hr : ∀ j p, p ∈ U j → ∀ d (w : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) w = c • w)
    (v : H r) (m : ℕ) (hj : p ∈ U j) (hk : p ∈ U k) :
    let t := transition P.N j k p
    let x := fun s : ℂ => (P.chart j).fromProd (p,s • ray v)
    let y := fun s : ℂ => ((P.chart k).toProd (x s)).1
    let b := fun s : ℂ => D.factor (P.g k) (P.g j) (x s)
    let Z := fun z : ℂ => truncated F m j p (z • ray v) 0
    (fun z : ℂ => b (Z z) * Z z -
      truncated F m k (y (Z z)) ((t⁻¹ * z) • ray v) 0) =O[𝓝 0] (fun z => z^(m+2)) := by
  intro t x y b Z
  have ht : Tendsto (fun z : ℂ => z • ray v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => z • ray v) := continuous_id.smul continuous_const
    have h := hc.tendsto 0
    change Tendsto _ _ (𝓝 ((0 : ℂ) • ray v)) at h
    rwa [zero_smul] at h
  have hray : (fun z : ℂ => ‖z • ray v‖ ^ (m+2)) =O[𝓝 0] (fun z => z^(m+2)) := by
    refine IsBigO.of_bound (‖ray v‖ ^ (m+2)) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_smul,mul_pow,norm_pow,mul_comm]
  have he := (isBigO_pi.mp (P.k2_swap hf m hj hk) 0).comp_tendsto ht
  refine (he.trans hray).congr' ?_ EventuallyEq.rfl
  have ht' := tendsto_const_nhds (x := p) |>.prodMk_nhds
    ((tangent_limit (trunc_tangent hf.hol m j) hj).comp ht)
  filter_upwards [ht'.eventually (P.normal_swap hj hk)] with z hz
  let a := truncated F m j p (z • ray v)
  change (P.swap j k (p,a)).2 = D.factor (P.g k) (P.g j) ((P.chart j).fromProd (p,a)) • a at hz
  change (P.swap j k (p,a)).2 0 - truncated F m k (P.swap j k (p,a)).1 (t⁻¹ • z • ray v) 0 = _
  rw [hz,Pi.smul_apply,smul_eq_mul,smul_smul,show a = Z z • ray v from k2_truncated_ray hr hj v m z,
    Pi.smul_apply,smul_eq_mul,ray_zero,mul_one]
  rfl

end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.k2_truncated_ray
#print axioms KT3.CI.Cover.k2_ray_trunc
