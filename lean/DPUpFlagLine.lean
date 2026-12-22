import DPUpFlagGauge

/-! # §5. The corrected polarizations restrict along the strict transforms -/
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

theorem radial_restrict (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f) :
    Intersection.restrictLine (Atlas.morphism (lift_regular c d f h hf ht))
      (Line.cl (divisorLine d)) = Line.cl (divisorLine c) := by
  let hr := lift_regular c d f h hf ht
  let P : ∀ z, Panel c d f z := fun z => Classical.choice (panel_exists c d f h hf ht z)
  let W : c.space → Opens c.space := fun z => (P z).W
  have cov : iSup W = ⊤ := top_unique fun z _ => Opens.mem_iSup.mpr ⟨z,(P z).mem⟩
  let M := divisorLine d
  let r : ChangeIndex (M.data.pullObject hr) W :=
    ⟨fun x => frameAt M (lift c d f x) (P x).b,fun x _ hz =>
      ⟨(P x).base hz,(P x).large hz⟩⟩
  let s : ChangeIndex (divisorLine c) W :=
    ⟨fun x => (P x).a,fun x _ hz => (P x).small hz⟩
  rw [Adjunction.pull_class]
  have he := Blow.power_rule (n := 0) (W := W) (fun x => (P x).u)
    (fun x _ h => (P x).good h) (fun x _ h => (P x).unit h) _ _ _ cov r s s
  rw [zero_smul,add_zero] at he
  apply he
  intro x y z hx hy
  have hv : factor (M.data.pullObject hr) (r.index x) (r.index y) z =
      factor M (P x).b (P y).b (lift c d f z) :=
    frame_entry M hr (lift c d f x) (lift c d f y) (P x).b (P y).b z
      (r.le x hx) (r.le y hy)
  rw [hv,pow_zero,mul_one]
  exact gauge (P x) (P y) hr hx hy

variable {i : A.object ⟶ B.object} (hi : ClosedEmbedding.Presentation i)
    (h : i.val.base p = q)

theorem exceptional_restrict :
    Intersection.restrictLine (liftMap c d hi h) (Line.cl (divisorLine d)) =
      Line.cl (divisorLine c) :=
  radial_restrict c d _ h (Adjunction.immersion_of_stalks i (ClosedEmbedding.surjective hi)) hi.closed

theorem corrected_restrict (L : HolBundle.Object A 1) (M : HolBundle.Object B 1)
    (hLM : Intersection.restrictLine i (Line.cl M) = Line.cl L) :
    Intersection.restrictLine (liftMap c d hi h) (Line.cl (Blow.corrected d M)) =
      Line.cl (Blow.corrected c L) := by
  rw [Blow.corrected_class,Blow.corrected_class,map_sub,exceptional_restrict,
    ← Intersection.restrict_comp,liftMap_comp,Intersection.restrict_comp,hLM]

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.radial_restrict
#print axioms KT3.CI.DP.Up.exceptional_restrict
#print axioms KT3.CI.DP.Up.corrected_restrict
