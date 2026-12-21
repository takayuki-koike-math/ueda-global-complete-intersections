import CIOverlap

/-! # Analyticity of functions pulled to product coordinates and of overlap changes -/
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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X → E}

/-- Pullback along the actual product parametrization in the chart chosen by the base atlas. -/
theorem pull (hp : p ∈ U) (hf : AX.Good f (e p)) :
    AnalyticAt ℂ (fun q : H (A.chart p).dim × H r =>
      f (P.fromProd ((A.chart p).e.symm q.1,q.2))) ((A.chart p).e p,0) := by
  let c := (A.chart p).e
  have ha : AnalyticAt ℂ (f ∘ P.c.symm) (P.c (e p)) :=
    (Atlas.good_iff P.ambient (P.trace p hp).1).mp hf
  have hb : AnalyticAt ℂ (P.d ∘ c.symm) (c p) := Atlas.good_chart P.axis (P.trace p hp).2.1
  have hb' : AnalyticAt ℂ (fun q : H (A.chart p).dim × H r =>
      P.d (c.symm q.1)) (c p,0) :=
    hb.comp_of_eq (f := @Prod.fst (H (A.chart p).dim) (H r)) analyticAt_fst rfl
  have ht : AnalyticAt ℂ (fun q : H (A.chart p).dim × H r =>
      P.split.symm (P.d (c.symm q.1),q.2)) (c p,0) :=
    (P.split.symm.analyticAt _).comp (hb'.prod analyticAt_snd)
  exact ha.comp_of_eq ht (by rw [c.left_inv (A.mem p),P.unsplit_zero hp])

theorem pull_fiber (hp : p ∈ U) (hf : AX.Good f (e p)) :
    AnalyticAt ℂ (fun z => f (P.fromProd (p,z))) 0 := by
  have ha : AnalyticAt ℂ (f ∘ P.c.symm) (P.c (e p)) :=
    (Atlas.good_iff P.ambient (P.trace p hp).1).mp hf
  have ht : AnalyticAt ℂ (fun z : H r => P.split.symm (P.d p,z)) 0 :=
    (P.split.symm.analyticAt _).comp (analyticAt_const.prod analyticAt_id)
  exact ha.comp_of_eq ht (P.unsplit_zero hp)

theorem analytic (hp : p ∈ U) (hq : p ∈ V) :
    AnalyticAt ℂ (chartChange A p
      (fun q => (Q.toProd (P.fromProd q)).1) (fun q => (Q.toProd (P.fromProd q)).2))
      ((A.chart p).e p,0) := by
  let c := (A.chart p).e
  let T (q : H (A.chart p).dim × H r) := Q.split (Q.c (P.fromProd (c.symm q.1,q.2)))
  have ha : AnalyticAt ℂ T (c p,0) :=
    (Q.split.analyticAt _).comp (P.pull hp (f := Q.c)
      (Atlas.good_chart Q.ambient (Q.trace p hq).1))
  have he : T (c p,0) = (Q.d p,0) := by
    simp only [T,c.left_inv (A.mem p),P.from_zero hp,(Q.trace p hq).2.2]
  have hb : AnalyticAt ℂ (c ∘ Q.d.symm) (Q.d p) :=
    (Atlas.good_iff Q.axis (Q.trace p hq).2.1).mp
      (Atlas.good_chart (A.admits_chart p) (A.mem p))
  exact (hb.comp_of_eq (analyticAt_fst.comp ha)
    (by rw [Function.comp_apply,he])).prod (analyticAt_snd.comp (f := T) ha)

end Patch
end
end KT3.CI
#print axioms KT3.CI.Patch.pull
#print axioms KT3.CI.Patch.pull_fiber
#print axioms KT3.CI.Patch.analytic
