import DPUpFlagRadial

/-! # §5. Comparing the local frames of the two exceptional line bundles -/
open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Up
noncomputable section
open AnalyticGeometry
attribute [local instance] OrderedCech.has_ext

variable {Y X : TopCat.{0}} [T2Space Y] [T2Space X]
    {A : Atlas Y} {B : Atlas X} {p : Y} {q : X} {n m : ℕ}
    (c : Center A p n) (d : Center B q m)
    (f : Y → X)

open Blow.Radial HolBundle HolBundle.Line AnalyticGeometry.Adjunction


structure Panel (x : c.space) where
  a : Idx n
  b : Idx m
  W : Opens c.space
  mem : x ∈ W
  small : ∀ {z}, z ∈ W → z ∈ U c a
  large : ∀ {z}, z ∈ W → lift c d f z ∈ U d b
  base : ∀ {z}, z ∈ W → lift c d f z ∈ (d.atlas.chart (lift c d f x)).e.source
  u : c.space → ℂ
  good : ∀ {z}, z ∈ W → c.atlas.Good u z
  unit : ∀ {z}, z ∈ W → u z ≠ 0
  eq : ∀ {z}, z ∈ W → equation d b (lift c d f z) = u z * equation c a z

theorem panel_exists (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f)
    (x : c.space) : Nonempty (Panel c d f x) := by
  obtain ⟨a,b,u,ha,hb,hg,hn,he⟩ := local_factor c d f h hf ht x
  have hv := (lift_regular c d f h hf ht x).1
  obtain ⟨D,hD,ho,hm⟩ := mem_nhds_iff.mp
    (((U c a).isOpen.eventually_mem ha).and
      ((hv.eventually ((U d b).isOpen.eventually_mem hb)).and
        ((hv.eventually ((d.atlas.chart _).e.open_source.eventually_mem
          (d.atlas.mem (lift c d f x)))).and
            (hg.near.and ((hg.continuousAt.eventually_ne hn).and he)))))
  exact ⟨a,b,⟨D,ho⟩,hm,fun h => (hD h).1,fun h => (hD h).2.1,fun h => (hD h).2.2.1,
    u,fun h => (hD h).2.2.2.1,fun h => (hD h).2.2.2.2.1,fun h => (hD h).2.2.2.2.2⟩

theorem equation_change {x : c.space} {a b : Idx n} (ha : x ∈ U c a) (hb : x ∈ U c b) :
    equation c a x = factor (divisorLine c) a b x * equation c b x := by
  rw [← component_eq c a ha,← component_eq c b hb]
  exact component_change (divisorLine c) (taut c) (i := a) (j := b) ha hb

variable {c d f}
variable {x y z : c.space} (P : Panel c d f x) (Q : Panel c d f y)

theorem gauge_away (hp : z ∈ P.W) (hq : z ∈ Q.W) (hz : z ∉ c.divisor) :
    Q.u z * factor (divisorLine d) P.b Q.b (lift c d f z) =
      P.u z * factor (divisorLine c) P.a Q.a z := by
  have hn : equation c Q.a z ≠ 0 := by
    rw [← eq_off c _ hz]
    exact nonzero c _ (Q.small hq)
  apply mul_right_cancel₀ hn
  have he := equation_change d (P.large hp) (Q.large hq)
  rw [P.eq hp,Q.eq hq,equation_change c (P.small hp) (Q.small hq)] at he
  calc
    _ = factor (divisorLine d) P.b Q.b (lift c d f z) * (Q.u z * equation c Q.a z) := by ring
    _ = _ := by rw [← he]; ring

theorem gauge (hr : c.atlas.Regular d.atlas (lift c d f)) (hp : z ∈ P.W) (hq : z ∈ Q.W) :
    Q.u z * factor (divisorLine d) P.b Q.b (lift c d f z) =
      P.u z * factor (divisorLine c) P.a Q.a z := by
  have hv := ((factor_good (divisorLine d) (i := P.b) (j := Q.b)
    (P.large hp) (Q.large hq)).comp (hr z)).continuousAt
  have hw := (factor_good (divisorLine c) (i := P.a) (j := Q.a)
    (P.small hp) (Q.small hq)).continuousAt
  by_contra h
  have ha := ((Q.good hq).continuousAt.mul hv).sub ((P.good hp).continuousAt.mul hw)
  have he := ha.eventually_ne (sub_ne_zero.mpr h)
  obtain ⟨w,hw,hw'⟩ := ((mem_closure_iff_frequently.mp (c.dense z)).and_eventually
    (he.and ((P.W.isOpen.eventually_mem hp).and (Q.W.isOpen.eventually_mem hq)))).exists
  exact hw'.1 (sub_eq_zero.mpr (gauge_away P Q hw'.2.1 hw'.2.2 hw))

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.panel_exists
#print axioms KT3.CI.DP.Up.gauge
