import DPCanonicalJac
import DPCanonicalCharts

/-! # From affine coordinates to a local expression in any line frames -/

open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open AnalyticGeometry.Adjunction Atlas
variable {X : TopCat.{0}} [T1Space X] {A : Atlas X} {p : X}
  (c : Center A p n) (b : A.Pure (n+1))

def coeff (i : c.space) : c.space → ℂ :=
  jac ((c.pure b).coord i) (b.coord (c.proj i)) c.proj

/-- A presentation of the reduced exceptional divisor by a line with its tautological
section. In particular its equation is the fiber variable up to a holomorphic unit. -/
structure Exceptional (L : HolBundle.Object c.atlas 1) where
  s : ∀ y,L.V y
  good : ∀ y,L.data.Good s y
  off : ∀ y, y ∉ c.divisor → ∀ i, y ∈ L.data.U i → component L s i y ≠ 0
  simple : ∀ y, y ∈ c.divisor → ∀ i, y ∈ L.data.U i →
    ∃ k, y ∈ (raw c k).source ∧ ∃ v : c.space → ℂ, c.atlas.Good v y ∧ v y ≠ 0 ∧
      ∀ᶠ z in 𝓝 y, raw c k z (Fin.last n) = v z * component L s i z

theorem local_compare {x : c.space}
    {a : OpenPartialHomeomorph c.space (H (n+1))}
    {d : OpenPartialHomeomorph X (H (n+1))}
    (ha : c.atlas.Admits ⟨n+1,a⟩) (hd : A.Admits ⟨n+1,d⟩)
    (hx : x ∈ a.source) (hy : c.proj x ∈ d.source)
    (t f : c.space → ℂ) (hf : c.atlas.Good f x) (hn : f x ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, jac a d c.proj z = f z * t z ^ n) :
    ∃ u : c.space → ℂ, c.atlas.Good u x ∧ u x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, coeff c b x z = u z * t z ^ n := by
  let q := c.pure b
  let w := jac (b.coord (c.proj x)) d id ∘ c.proj
  let g := jac (q.coord x) a id
  have hw : c.atlas.Good w x :=
    (jac_good A.identity (b.admitted _) hd (b.mem _) hy).comp (c.regular x)
  have nw : w x ≠ 0 := jac_ne (b.admitted _) hd (b.mem _) hy
  have hg : c.atlas.Good g x := jac_good c.atlas.identity (q.admitted _) ha (q.mem _) hx
  have ng : g x ≠ 0 := jac_ne (q.admitted _) ha (q.mem _) hx
  refine ⟨fun z => (w z)⁻¹ * (f z * g z),AnalyticAt.mul
    (c.atlas.functions.inv hw nw) (AnalyticAt.mul hf hg),
    mul_ne_zero (inv_ne_zero nw) (mul_ne_zero hn ng),?_⟩
  filter_upwards [he,a.open_source.eventually_mem hx,
    (c.regular x).1.eventually (d.open_source.eventually_mem hy),
    (q.coord x).open_source.eventually_mem (q.mem x),
    (c.regular x).1.eventually ((b.coord _).open_source.eventually_mem (b.mem (c.proj x)))]
    with z hz hza hzd hzu hzv
  have h : w z * coeff c b x z = jac a d c.proj z * g z :=
    jac_change c.regular (q.admitted _) (b.admitted _) ha hd hzu hzv hza hzd
  rw [hz] at h
  apply mul_left_cancel₀ (show w z ≠ 0 from jac_ne (b.admitted _) hd hzv hzd)
  rw [h,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (show w z ≠ 0 from
    jac_ne (b.admitted _) hd hzv hzd)]
  ring

theorem local_factor {L : HolBundle.Object c.atlas 1} (e : Exceptional c L)
    (x : c.space) (i : L.data.I) (hi : x ∈ L.data.U i) :
    ∃ u : c.space → ℂ, c.atlas.Good u x ∧ u x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, coeff c b x z = u z * component L e.s i z ^ n := by
  by_cases hx : x ∈ c.divisor
  · obtain ⟨k,hk,v,hv,nv,ev⟩ := e.simple x hx i hi
    refine local_compare c b (raw_admitted c k) c.admitted hk hk.1 _
      (fun z => (-1 : ℂ) ^ (k.val + n) * v z ^ n)
      (AnalyticAt.mul analyticAt_const (AnalyticAt.pow hv _))
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ nv)) ?_
    filter_upwards [ev,(raw c k).open_source.eventually_mem hk] with z hz h
    unfold jac
    rw [raw_det c k h,hz,mul_pow,mul_assoc]
  have ht := component_good L e.s (e.good x) hi
  have nt := e.off x hx i hi
  have hs : x ∈ (outer c b (c.proj x)).source := ⟨hx,b.mem _⟩
  refine local_compare c b (outer_admitted c b _) (b.admitted _) hs (b.mem (c.proj x)) _
    (fun z => (component L e.s i z)⁻¹ ^ n)
    (AnalyticAt.pow (c.atlas.functions.inv ht nt) _) (pow_ne_zero _ (inv_ne_zero nt)) ?_
  filter_upwards [ht.continuousAt.eventually_ne nt,
    (outer c b (c.proj x)).open_source.eventually_mem hs] with z hn h
  unfold jac
  rw [outer_det c b _ h,← mul_pow, inv_mul_cancel₀ hn,one_pow]

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.local_compare
#print axioms KT3.CI.DP.Blow.local_factor
