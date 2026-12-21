import CIOverlapStalk
import CIOverlapAnalytic

/-! # The local analytic ring identified by a product parametrization -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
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
    {e : Y → X} {U V : Opens Y} {n m r : ℕ} {p : Y}

namespace Patch
variable (P : Patch A AX e U n r) (Q : Patch A AX e V m r)

open KT3.Jet

def into (p : Y) (q : H (A.chart p).dim × H r) : X :=
  P.fromProd ((A.chart p).e.symm q.1,q.2)

def out (p : Y) (x : X) : H (A.chart p).dim × H r :=
  ((A.chart p).e (P.toProd x).1,(P.toProd x).2)

theorem out_zero (hp : p ∈ U) : P.out p (e p) = ((A.chart p).e p,0) := by
  rw [out,P.to_zero hp]

theorem out_good (hp : p ∈ U) : AX.Good (P.out p) (e p) := by
  let c := (A.chart p).e
  have ha : AnalyticAt ℂ (fun x => P.split (P.c ((AX.chart (e p)).e.symm x))) ((AX.chart (e p)).e (e p)) := by
    exact (P.split.analyticAt _).comp (f := P.c ∘ (AX.chart (e p)).e.symm)
      (Atlas.good_chart P.ambient (P.trace p hp).1)
  have he : P.split (P.c ((AX.chart (e p)).e.symm ((AX.chart (e p)).e (e p)))) =
      (P.d p,0) := by
    rw [(AX.chart (e p)).e.left_inv (AX.mem _),(P.trace p hp).2.2]
  have hb : AnalyticAt ℂ (c ∘ P.d.symm) (P.d p) :=
    (Atlas.good_iff P.axis (P.trace p hp).2.1).mp
      (Atlas.good_chart (A.admits_chart p) (A.mem p))
  exact (hb.comp_of_eq (analyticAt_fst.comp ha)
    (by rw [Function.comp_apply,he])).prod (analyticAt_snd.comp (f := fun x => P.split (P.c ((AX.chart (e p)).e.symm x))) ha)

def param (hp : p ∈ U) : Param AX (e p) ((A.chart p).e p,(0 : H r)) where
  into := P.into p
  out := P.out p
  forward := (P.from_tendsto hp).comp
    ((((A.chart p).e.tendsto_symm (A.mem p)).comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto)
  back := by simpa only [P.out_zero hp] using (P.out_good hp).continuousAt.tendsto
  left := by
    let c := (A.chart p).e
    have ht : Tendsto (fun q : H (A.chart p).dim × H r => (c.symm q.1,q.2))
        (𝓝 (c p,0)) (𝓝 (p,0)) :=
      ((c.tendsto_symm (A.mem p)).comp continuousAt_fst.tendsto).prodMk_nhds
        continuousAt_snd.tendsto
    filter_upwards [ht.eventually (P.to_from hp),continuousAt_fst.eventually
      (c.open_target.eventually_mem (c.map_source (A.mem p)))] with q he hq
    dsimp only [c] at he hq
    simp only [out,into,he,(A.chart p).e.right_inv hq]
  right := by
    filter_upwards [P.from_to hp,(P.to_tendsto hp).eventually
      (continuousAt_fst.eventually ((A.chart p).e.open_source.eventually_mem (A.mem p)))] with x hx he
    simp only [into,out,(A.chart p).e.left_inv he,hx]
  pull _ h := P.pull hp h
  push f hf := by
    have he : (P.out p ∘ (AX.chart (e p)).e.symm) ((AX.chart (e p)).e (e p)) =
        ((A.chart p).e p,0) := by
      rw [Function.comp_apply,(AX.chart (e p)).e.left_inv (AX.mem _),P.out_zero hp]
    exact hf.comp_of_eq (f := P.out p ∘ (AX.chart (e p)).e.symm) (P.out_good hp) he

theorem param_zero (hp : p ∈ U) :
    ∀ᶠ x in 𝓝 ((A.chart p).e p), (P.param hp).into (x,0) = e ((A.chart p).e.symm x) := by
  filter_upwards [((A.chart p).e.tendsto_symm (A.mem p)).eventually (U.isOpen.eventually_mem hp)]
    with x hx
  exact P.from_zero hx


end Patch
end
end KT3.CI
#print axioms KT3.CI.Patch.out_zero
#print axioms KT3.CI.Patch.out_good
#print axioms KT3.CI.Patch.param_zero
