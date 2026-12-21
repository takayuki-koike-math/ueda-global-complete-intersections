import CIOverlapAnalytic

/-! # Equivalence of the full ambient differential and the normalized first fiber jet -/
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


def localize (u : X → H r) : PatchMap (Fin r) Y :=
  fun y v => u (P.fromProd (y,v))

def ambientMap (u : PatchMap (Fin r) Y) : X → H r :=
  fun x => u (P.toProd x).1 (P.toProd x).2

def normalMap : H (n+r) →L[ℂ] H r :=
  (ContinuousLinearMap.snd ℂ (H n) (H r)).comp P.split.toContinuousLinearMap

/-- In the admitted ambient chart the differential is the actual transverse projection. -/
def Normalized (u : X → H r) : Prop :=
  ∀ p ∈ U, AX.Good u (e p) ∧ u (e p) = 0 ∧
    HasFDerivAt (u ∘ P.c.symm) P.normalMap (P.c (e p))

theorem localize_tangent {u : X → H r} (hu : P.Normalized u) :
    Tangent A U (P.localize u) := by
  intro p hp
  obtain ⟨hg,hz,hd⟩ := hu p hp
  refine ⟨P.pull hp hg,by rw [localize,P.from_zero hp,hz],?_⟩
  rw [← P.unsplit_zero hp] at hd
  have he := hd.comp (P.d p,0) P.split.symm.hasFDerivAt
  have hf := he.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) (P.d p) (0 : H r))
  have eq : (P.normalMap.comp P.split.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inr ℂ (H n) (H r)) = ContinuousLinearMap.id ℂ (H r) := by
    apply ContinuousLinearMap.ext
    intro v
    change (P.split (P.split.symm (0,v))).2 = v
    rw [P.split.apply_symm_apply]
  rw [← eq]
  exact hf

variable {u : PatchMap (Fin r) Y}

theorem axis_good (hu : Tangent A U u) (hp : p ∈ U) :
    AnalyticAt ℂ (fun z : H n × H r => u (P.d.symm z.1) z.2) (P.d p,0) := by
  let c := (A.chart p).e
  have he : p ∈ P.d.source := (P.trace p hp).2.1
  have hf : AnalyticAt ℂ (localMap A p u) (c p,0) := (hu p hp).1
  have hb : AnalyticAt ℂ (c ∘ P.d.symm) (P.d p) :=
    (Atlas.good_iff P.axis he).mp (Atlas.good_chart (A.admits_chart p) (A.mem p))
  have ha : AnalyticAt ℂ (fun z : H n × H r => c (P.d.symm z.1)) (P.d p,0) :=
    hb.comp_of_eq (f := @Prod.fst (H n) (H r)) analyticAt_fst rfl
  have hc : AnalyticAt ℂ (fun z : H n × H r => (c (P.d.symm z.1),z.2)) (P.d p,0) :=
    ha.prod analyticAt_snd
  apply (hf.comp_of_eq hc (by rw [P.d.left_inv he])).congr
  filter_upwards [continuousAt_fst.eventually ((P.d.tendsto_symm he).eventually
    (c.open_source.eventually_mem (A.mem p)))] with z hz
  change u (c.symm (c (P.d.symm z.1))) z.2 = u (P.d.symm z.1) z.2
  rw [c.left_inv hz]

theorem axis_derivative (hu : Tangent A U u) (hp : p ∈ U) :
    HasFDerivAt (fun z : H n × H r => u (P.d.symm z.1) z.2)
      (ContinuousLinearMap.snd ℂ (H n) (H r)) (P.d p,0) := by
  let b (z : H n × H r) := u (P.d.symm z.1) z.2
  let L := fderiv ℂ b (P.d p,0)
  have hd : HasFDerivAt b L (P.d p,0) := (P.axis_good hu hp).differentiableAt.hasFDerivAt
  have he : p ∈ P.d.source := (P.trace p hp).2.1
  have hb (z : H n) : L (z,0) = 0 := by
    have h₁ := hd.comp (P.d p) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (P.d p) (0 : H r))
    have h₂ : HasFDerivAt (fun y => b (y,0)) (0 : H n →L[ℂ] H r) (P.d p) := by
      apply (hasFDerivAt_const (𝕜 := ℂ) (0 : H r) (P.d p)).congr_of_eventuallyEq
      filter_upwards [(P.d.tendsto_symm he).eventually (U.isOpen.eventually_mem hp)] with y hy
      exact (hu _ hy).2.1
    exact DFunLike.congr_fun (h₁.unique h₂) z
  have hv (v : H r) : L (0,v) = v := by
    have h₁ := hd.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) (P.d p) (0 : H r))
    have h₂ : HasFDerivAt (fun z => b (P.d p,z)) (ContinuousLinearMap.id ℂ (H r)) 0 := by
      change HasFDerivAt (u (P.d.symm (P.d p))) _ _
      rw [P.d.left_inv he]
      exact (hu p hp).2.2
    exact DFunLike.congr_fun (h₁.unique h₂) v
  have eq : L = ContinuousLinearMap.snd ℂ (H n) (H r) := by
    apply ContinuousLinearMap.ext
    rintro ⟨z,v⟩
    rw [show (z,v) = (z,(0 : H r)) + (0,v) by simp,map_add,hb,hv,zero_add]
    exact (zero_add v).symm
  rw [← eq]
  exact hd

theorem ambient_normalized (hu : Tangent A U u) : P.Normalized (P.ambientMap u) := by
  intro p hp
  have hc := (P.trace p hp).1
  let b (z : H n × H r) := u (P.d.symm z.1) z.2
  have he : P.ambientMap u ∘ P.c.symm =ᶠ[𝓝 (P.c (e p))] b ∘ P.split := by
    filter_upwards [P.c.open_target.eventually_mem (P.c.map_source hc)] with z hz
    simp only [ambientMap,b,toProd,Function.comp_apply,P.c.right_inv hz]
  refine ⟨(Atlas.good_iff P.ambient hc).mpr ?_,?_,?_⟩
  · exact ((P.axis_good hu hp).comp_of_eq (P.split.analyticAt _) (P.trace p hp).2.2).congr he.symm
  · rw [ambientMap,P.to_zero hp]
    exact (hu _ hp).2.1
  · have hd : HasFDerivAt b (ContinuousLinearMap.snd ℂ (H n) (H r)) (P.split (P.c (e p))) := by
      rw [(P.trace p hp).2.2]
      exact P.axis_derivative hu hp
    exact (hd.comp (P.c (e p)) P.split.hasFDerivAt).congr_of_eventuallyEq he

end Patch
end
end KT3.CI
#print axioms KT3.CI.Patch.localize_tangent
#print axioms KT3.CI.Patch.axis_good
#print axioms KT3.CI.Patch.axis_derivative
#print axioms KT3.CI.Patch.ambient_normalized
