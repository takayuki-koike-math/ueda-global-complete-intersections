module

public import NormalPlaneCoord

/-! # Smooth normal coordinates and their inverse -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] 
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "JY" => 𝓘(ℝ,F)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)


open LocalPlane


local notation "JD" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)
local notation "JC" => 𝓘(ℝ,ℂ)

/-- Smoothness of the evaluation of a moving linear frame. -/
theorem smooth_plane_eval {y : Y} (u v : (y : Y) → TangentSpace JM (i y))
    (hu : ContMDiffAt JY JT ∞ (fun t => (⟨i t,u t⟩ : TM)) y)
    (hv : ContMDiffAt JY JT ∞ (fun t => (⟨i t,v t⟩ : TM)) y)
    (z : ℂ) :
    ContMDiffAt JD JT ∞ (fun q : Y × ℂ =>
      (⟨i q.1,q.2.re • u q.1 + q.2.im • v q.1⟩ : TM)) (y,z) := by
  have hf : ContMDiffAt JD JY ∞ Prod.fst (y,z) := contMDiffAt_fst
  have hs : ContMDiffAt JD JC ∞ Prod.snd (y,z) := contMDiffAt_snd
  have hr := (Complex.reCLM.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp (y,z) hs
  have him := (Complex.imCLM.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp (y,z) hs
  obtain ⟨hb,h₁⟩ := Bundle.contMDiffAt_totalSpace_iff.mp (hu.comp (y,z) hf)
  have h₂ := (Bundle.contMDiffAt_totalSpace_iff.mp (hv.comp (y,z) hf)).2
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨hb,?_⟩
  simp only [Function.comp_apply,TangentBundle.trivializationAt_apply,map_smul,map_add] at h₁ h₂ ⊢
  exact (hr.smul h₁).add (him.smul h₂)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ Y]

include hi in
/-- Smooth coordinates on every normal fibre over the chosen base neighbourhood.
A smooth map into the normal bundle is read by pairing with the two axes. -/
theorem exists_local_coordinates (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ e : (Y × ℂ) ≃ normalSet g F i,
      (∀ q, (e q).val.1 = q.1) ∧ (∀ q, normalLength g (e q) = ‖q.2‖) ∧
      ∀ᶠ y in 𝓝 p, (∀ z : ℂ, ContinuousAt e (y,z) ∧
        ContMDiffAt JD JT ∞ (fun q => (e q).val.2) (y,z)) ∧
        ∀ (d : M → normalSet g F i) (x : M), (d x).val.1 = y →
          SmoothPair (A:=E) F (fun q => (d q).val) x → ContMDiffAt JM JD ∞ (e.symm ∘ d) x := by
  obtain ⟨u,v,h⟩ := exists_local_pair g hi hdim p
  choose L hL hspan using fun y => adapted_plane g y (u y) (v y) (finrank_perpendicular g hi hdim y)
  let e := planeEquiv g L
  refine ⟨e,fun _ => rfl,fun q => hL q.1 q.2,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have hh := hy.self_of_nhds
  constructor
  · intro z
    have ht : ContMDiffAt JD JT ∞ (fun q => (e q).val.2) (y,z) := by
      apply (smooth_plane_eval u v hh.1 hh.2.1 z).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto (y,z)).eventually hy] with q hq
      exact congrArg (fun w : ↥(perpendicular g F i q.1) => (⟨i q.1,w.val⟩ : TM))
        ((hspan q.1 hq.2.2).1 q.2)
    have hc : ContinuousAt (fun q => (e q).val) (y,z) := continuousAt_fst.prodMk ht.continuousAt
    exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr hc,ht⟩
  · intro d x hx hd
    subst y
    apply (smooth_read g u v d hd hh.1 hh.2.1).congr_of_eventuallyEq
    filter_upwards [hd.1.continuousAt.eventually hy] with q hq
    exact Prod.ext rfl ((hspan (d q).val.1 hq.2.2).2
      ⟨(d q).val.2.snd,(mem_perpendicular g _ _).mpr (d q).property.2⟩)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Y] in
/-- In equal dimensions a smooth local left inverse already forces a bijective differential. -/
theorem bijective_normal_derivative {f : Y × ℂ → M} {k : M → Y × ℂ} {q : Y × ℂ}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2)
    (hf : ContMDiffAt JD JM ∞ f q)
    (hk : ContMDiffAt JM JD ∞ k (f q)) (h : k ∘ f =ᶠ[𝓝 q] id) :
    Function.Bijective (mfderiv JD JM f q) := by
  have hl := mfderiv_comp q (hk.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [h.mfderiv_eq,mfderiv_id] at hl
  have hd : Module.finrank ℝ (TangentSpace JD q) = Module.finrank ℝ (TangentSpace JM (f q)) := by
    change Module.finrank ℝ (F × ℂ) = Module.finrank ℝ E
    rw [Module.finrank_prod,Complex.finrank_real_complex,hdim]
  have hin : Function.Injective (mfderiv JD JM f q).toLinearMap := by
    intro a b he
    have ha := DFunLike.congr_fun hl a
    have hb := DFunLike.congr_fun hl b
    exact ha.trans ((congrArg (mfderiv JM JD k (f q)) he).trans hb.symm)
  exact ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hin⟩

end ANNS.NormalTube
#print axioms ANNS.NormalTube.exists_local_coordinates
#print axioms ANNS.NormalTube.bijective_normal_derivative