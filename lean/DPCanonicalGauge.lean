import DPCanonicalLocal

/-! # Extension of the local determinant gauge across the exceptional locus -/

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
open AnalyticGeometry AnalyticGeometry.Adjunction Atlas HolBundle HolBundle.Line
variable {X : TopCat.{0}} [T1Space X] {A : Atlas X} {p : X}
  {c : Center A p n} {b : A.Pure (n+1)}
  {L : HolBundle.Object c.atlas 1} {e : Exceptional c L}


structure Patch (b : A.Pure (n+1)) (e : Exceptional c L) (x : c.space) where
  i : L.data.I
  W : Opens c.space
  mem : x ∈ W
  up : ∀ {z}, z ∈ W → z ∈ ((c.pure b).coord x).source
  down : ∀ {z}, z ∈ W → c.proj z ∈ (b.coord (c.proj x)).source
  line : ∀ {z}, z ∈ W → z ∈ L.data.U i
  u : c.space → ℂ
  good : ∀ {z}, z ∈ W → c.atlas.Good u z
  unit : ∀ {z}, z ∈ W → u z ≠ 0
  part : ∀ {z}, z ∈ W → coeff c b x z = u z * component L e.s i z ^ n

theorem patch_exists (b : A.Pure (n+1)) (e : Exceptional c L) (x : c.space) :
    Nonempty (Patch b e x) := by
  obtain ⟨i,hi⟩ := L.data.cover x
  obtain ⟨u,hg,hn,he⟩ := local_factor c b e x i hi
  let q := c.pure b
  obtain ⟨D,hD,ho,hm⟩ := mem_nhds_iff.mp
    (((q.coord x).open_source.eventually_mem (q.mem x)).and
      (((c.regular x).1.eventually ((b.coord _).open_source.eventually_mem (b.mem (c.proj x)))).and
        (((L.data.U i).isOpen.eventually_mem hi).and
          (hg.near.and ((hg.continuousAt.eventually_ne hn).and he)))))
  exact ⟨i,⟨D,ho⟩,hm,fun h => (hD h).1,fun h => (hD h).2.1,fun h => (hD h).2.2.1,
    u,fun h => (hD h).2.2.2.1, fun h => (hD h).2.2.2.2.1, fun h => (hD h).2.2.2.2.2⟩

variable {x y z : c.space} (P : Patch b e x) (Q : Patch b e y)

theorem away (hp : z ∈ P.W) (hq : z ∈ Q.W) (hz : z ∉ c.divisor) :
    Q.u z * Adjunction.jac (c.pure b) x y z = P.u z *
    (Adjunction.jac b (c.proj x) (c.proj y) (c.proj z) * factor L P.i Q.i z ^ n) := by
  have h : Adjunction.jac b (c.proj x) (c.proj y) (c.proj z) * coeff c b x z =
      coeff c b y z * Adjunction.jac (c.pure b) x y z := by
    rw [jac_eq b (P.down hp) (Q.down hq),jac_eq (c.pure b) (P.up hp) (Q.up hq)]
    have je := jac_change c.regular ((c.pure b).admitted x) (b.admitted (c.proj x))
      ((c.pure b).admitted y) (b.admitted (c.proj y)) (P.up hp) (P.down hp) (Q.up hq) (Q.down hq)
    exact je
  rw [P.part hp,Q.part hq,component_change L e.s (P.line hp) (Q.line hq),mul_pow] at h
  apply mul_right_cancel₀ (pow_ne_zero n (e.off z hz Q.i (Q.line hq)))
  calc
    _ = Q.u z * component L e.s Q.i z ^ n * Adjunction.jac (c.pure b) x y z := by ring
    _ = _ := by rw [← h]; ring

theorem gauge (hp : z ∈ P.W) (hq : z ∈ Q.W) :
    Q.u z * Adjunction.jac (c.pure b) x y z = P.u z *
    (Adjunction.jac b (c.proj x) (c.proj y) (c.proj z) * factor L P.i Q.i z ^ n) := by
  have hu : ContinuousAt (Adjunction.jac (c.pure b) x y) z :=
    (factor_good (Tangent.canonical (c.pure b)) (i:=x) (j:=y) (P.up hp) (Q.up hq)).continuousAt
  have hd : ContinuousAt (Adjunction.jac b (c.proj x) (c.proj y) ∘ c.proj) z :=
    ((factor_good (Tangent.canonical b) (i:=c.proj x) (j:=c.proj y)
      (P.down hp) (Q.down hq)).comp (c.regular z)).continuousAt
  have hl := (factor_good L (P.line hp) (Q.line hq)).continuousAt
  by_contra h
  have ha := ((Q.good hq).continuousAt.mul hu).sub
    ((P.good hp).continuousAt.mul (hd.mul (hl.pow n)))
  have he := ha.eventually_ne (sub_ne_zero.mpr h)
  obtain ⟨w,hw,hw'⟩ := ((mem_closure_iff_frequently.mp (c.dense z)).and_eventually
    (he.and ((P.W.isOpen.eventually_mem hp).and (Q.W.isOpen.eventually_mem hq)))).exists
  exact hw'.1 (sub_eq_zero.mpr (away P Q hw'.2.1 hw'.2.2 hw))

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.patch_exists
#print axioms KT3.CI.DP.Blow.away
#print axioms KT3.CI.DP.Blow.gauge
