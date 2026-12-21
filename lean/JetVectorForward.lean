import JetVectorType
import JetVectorLimit
import JetVectorExpand
import JetVectorClose

/-! # Intrinsic determination of the forward jets

On a common normal ray, the known lower terms cancel even though the
base point in the second chart moves. Taking the first surviving term
gives the character of degree 1 minus the total degree. -/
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
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {B : Coordinates N ι} {u v : System J ι Y}

theorem ray_diff {V : Opens Y} {a b : PatchMap ι Y}
    (ha : Tangent A V a) (hb : Tangent A V b) (hp : p ∈ V)
    (eq : ∀ y, y ∈ V → ∀ e, e < d → coeffAt a y e = coeffAt b y e)
    {y : ℂ → Y} {z : ℂ → ι → ℂ} {w : ι → ℂ}
    (hy : Tendsto y (𝓝[≠] 0) (𝓝 p)) (hz : Scaled z w) :
    Leading (fun t => a (y t) (z t) - b (y t) (z t)) d
      (Term (coeffAt a p d) w - Term (coeffAt b p d) w) := by
  have lead (c : PatchMap ι Y) (hc : Tangent A V c) :
      Leading (fun t => c (y t) (z t) - part (coeffAt c (y t)) d (z t)) d
        (Term (coeffAt c p d) w) := by
    have h0 := leading_error (d := d) (coeff_expansion hc hp (d+1)) hy hz
    have h1 : Tendsto (fun t => coeffAt c (y t) d) (𝓝[≠] 0) (𝓝 (coeffAt c p d)) :=
      tendsto_pi_nhds.mpr fun l => ((coeff_good hc hp d l).continuousAt.tendsto.comp hy)
    have ht := h0.add (leading_term h1 hz)
    rw [zero_add] at ht
    apply ht.congr
    filter_upwards with t
    rw [part_succ]
    abel
  apply ((lead a ha).sub (lead b hb)).congr
  filter_upwards [hy.eventually (V.isOpen.eventually_mem hp)] with t ht
  rw [part_congr (eq _ ht),sub_sub_sub_cancel_right]

theorem ray_equation (hu : OfType A B (d+1) u) (hv : OfType A B (d+1) v)
    (eq : ∀ j y, y ∈ U j → ∀ e, e < d → coeffAt (u j) y e = coeffAt (v j) y e)
    (hj : p ∈ U j) (hk : p ∈ U k) :
    difference (transition N j k p) (coeffAt (u j) p d) (coeffAt (u k) p d) =
    difference (transition N j k p) (coeffAt (v j) p d) (coeffAt (v k) p d) := by
  let t := transition N j k p
  apply homogeneous_injective
  funext l z
  let w := (NormalExpansion.coordinates ι) z
  have right := ray_diff (hu.tangent j) (hv.tangent j) hj (eq j) tendsto_const_nhds (scaled_line w)
  have ht := (B.along j k p hj hk).comp
    (tendsto_const_nhds.prodMk_nhds (scaled_line w).tendsto_zero)
  have left := ray_diff (hu.tangent k) (hv.tangent k) hk (eq k)
    (y := fun r => B.base j k (p,r • w)) (continuous_fst.continuousAt.tendsto.comp ht) (B.first j k p hj hk w)
  have zero := leading_error (d := d) ((hu.glue j k p hj hk).sub (hv.glue j k p hj hk))
    tendsto_const_nhds (scaled_line w)
  have h := ((left.smul t).sub right).unique (zero.congr (by
    filter_upwards with r
    simp only [defect,smul_sub,t]
    abel))
  rw [difference_apply (transition_ne N j k p),difference_apply (transition_ne N j k p)]
  have he := congrFun h l
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  change t * Term (coeffAt (u k) p d) (t⁻¹ • w) l - Term (coeffAt (u j) p d) w l =
    t * Term (coeffAt (v k) p d) (t⁻¹ • w) l - Term (coeffAt (v j) p d) w l
  linear_combination he

open KT3.SerreRestriction.StepTwo.ProductCover
open KT3.FlatPicard

theorem coefficients_equal [CompactSpace Y] [ConnectedSpace Y] (cov : iSup U = ⊤)
    (cl : Cech.Closed N)
    (nt : ∀ d : ℕ, 0 < d → Cech.classOf cov (negative N d) (negative_closed cl d) ≠ 0)
    (hu : OfType A B m u) (hv : OfType A B m v) (d : ℕ) (hd : d < m) :
    ∀ j y, y ∈ U j → coeffAt (u j) y d = coeffAt (v j) y d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    refine jet_cech_unique (A := A) cov N cl (nt (d+1) (Nat.succ_pos d))
      (fun j p => coeffAt (u j) p d) (fun j p => coeffAt (v j) p d)
      (fun a j _ hj => coeff_good (hu.tangent j) hj d a)
      (fun a j _ hj => coeff_good (hv.tangent j) hj d a) ?_
    intro j k p hj hk a
    exact congrFun (ray_equation (d := d) (hu.lower hd) (hv.lower hd)
      (fun j y hy e he => ih e he (he.trans hd) j y hy) hj hk) a

end
end KT3.VectorJet
#print axioms KT3.VectorJet.ray_diff
#print axioms KT3.VectorJet.ray_equation
#print axioms KT3.VectorJet.coefficients_equal
