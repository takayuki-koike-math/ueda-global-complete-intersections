import CIMixedMove
import CIAtlasChanges

/-! # Composition with either atlas on triple intersections -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.VectorJet ANNS.ChapterIII.FiberExpansion
open ANNS.ChapterIII.ComplexTangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r m : ℕ}
    {D : LineAtlas i r} {p : Y}
namespace Cover
variable {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    (P : Cover D n U) (E : D.Reframe) (Q : Cover E.atlas n V) {j k : J} {a b : K}
    {x y : PatchMap (Fin r) Y}

variable [CompactSpace Y] [ConnectedSpace Y]

theorem move_near (hj : p ∈ U j) (ha : p ∈ V a) (h : Near x y p m) :
    Near (P.move E Q j a x) (P.move E Q j a y) p m := by
  unfold Near at h
  refine (((h.comp_tendsto ((P.chart j).mixed_along (Q.chart a) hj ha)).trans
    (((P.chart j).mixed_bound (Q.chart a) hj ha).norm_left.pow (m+2))).const_smul_left
      (P.scale E Q j a p)).congr' ?_ EventuallyEq.rfl
  filter_upwards [continuousAt_fst.eventually (P.scale_const E Q hj ha)] with q hq
  simp only [Pi.smul_apply,Function.comp_apply,move,smul_sub,hq]

theorem move_right (hj : p ∈ U j) (ha : p ∈ V a) (hb : p ∈ V b)
    (x : PatchMap (Fin r) Y) (m : ℕ) :
    Near (P.move E Q j a (transport Q.changes a b x)) (P.move E Q j b x) p m := by
  refine IsBigO.of_bound 0 ?_
  have ht : Tendsto (fun z => (P.between E Q j a z).1) (𝓝 (p,0)) (𝓝 p) :=
    continuousAt_fst.tendsto.comp ((P.chart j).mixed_along (Q.chart a) hj ha)
  filter_upwards [(P.chart j).mixed_comp (Q.chart a) (Q.chart b) hj ha,
    ht.eventually (Overlap.eventual_transition Q.N ha hb),
    continuousAt_fst.eventually (P.scale_const E Q hj ha),
    continuousAt_fst.eventually (P.scale_const E Q hj hb)] with q hc ht' hj' hk'
  have e : P.move E Q j a (transport Q.changes a b x) q.1 q.2 =
      P.move E Q j b x q.1 q.2 := by
    change P.scale E Q j a q.1 • transition Q.N a b (P.between E Q j a q).1 •
      x ((Q.chart a).mixed (Q.chart b) (P.between E Q j a q)).1
        ((Q.chart a).mixed (Q.chart b) (P.between E Q j a q)).2 =
      P.scale E Q j b q.1 • x (P.between E Q j b q).1 (P.between E Q j b q).2
    change (Q.chart a).mixed (Q.chart b) (P.between E Q j a q) = P.between E Q j b q at hc
    rw [hc,ht',hj',hk',smul_smul,Q.read ha hb]
    exact congrArg (· • x (P.between E Q j b q).1 (P.between E Q j b q).2)
      (E.phase_mul (P.sub j p hj) (Q.sub a p ha) (Q.sub b p hb))
  rw [e,sub_self,norm_zero,zero_mul]

theorem move_left (hj : p ∈ U j) (hk : p ∈ U k) (ha : p ∈ V a)
    (x : PatchMap (Fin r) Y) (m : ℕ) :
    Near (transport P.changes j k (P.move E Q k a x)) (P.move E Q j a x) p m := by
  refine IsBigO.of_bound 0 ?_
  have ht : Tendsto (fun z => (P.swap j k z).1) (𝓝 (p,0)) (𝓝 p) :=
    continuousAt_fst.tendsto.comp (P.changes.along hj hk)
  filter_upwards [(P.chart j).mixed_comp (P.chart k) (Q.chart a) hj hk,
    ht.eventually (P.scale_const E Q hk ha),
    continuousAt_fst.eventually (Overlap.eventual_transition P.N hj hk),
    continuousAt_fst.eventually (P.scale_const E Q hj ha)] with q hc ht' hj' hk'
  have e : transport P.changes j k (P.move E Q k a x) q.1 q.2 =
      P.move E Q j a x q.1 q.2 := by
    change transition P.N j k q.1 • P.scale E Q k a (P.swap j k q).1 •
      x (P.between E Q k a (P.swap j k q)).1 (P.between E Q k a (P.swap j k q)).2 =
      P.scale E Q j a q.1 • x (P.between E Q j a q).1 (P.between E Q j a q).2
    change P.between E Q k a (P.swap j k q) = P.between E Q j a q at hc
    rw [hc,ht',hj',hk',smul_smul,P.read hj hk]
    exact congrArg (· • x (P.between E Q j a q).1 (P.between E Q j a q).2)
      (E.mul_phase (P.sub j p hj) (P.sub k p hk) (Q.sub a p ha))
  rw [e,sub_self,norm_zero,zero_mul]

end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.move_near
#print axioms KT3.CI.Cover.move_right
#print axioms KT3.CI.Cover.move_left
