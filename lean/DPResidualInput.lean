import DPStrictAway
import DPDivide

/-! # Local rank for pulled-back sections and matrix division in the center chart -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

open HolBundle
variable {X Y : TopCat.{0}} [T1Space X] {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {F : HolBundle.Object AX 1}
    {s : Fin m → Descent.Frame.sec F.sheaf ⊤} (c : Center AX (i.val.base q) r)
    {z : c.space}

omit [T1Space X] in
theorem onto_via {T : Type} [TopologicalSpace T] {B : Atlas T}
    (g : X → H m) {x : X} (b : OpenPartialHomeomorph X (H n)) (hb : AX.Admits ⟨n,b⟩)
    (hx : x ∈ b.source) (hg : AX.Good g x)
    (hs : Function.Surjective (fderiv ℂ (g ∘ b.symm) (b x)))
    (P : T → X) (J : X → T) (hP : B.RegularAt AX P (J x)) (hJ : AX.RegularAt B J x)
    (he : ∀ y, P (J y) = y) {l : ℕ} (a : OpenPartialHomeomorph T (H l))
    (ha : B.Admits ⟨l,a⟩) (hz : J x ∈ a.source) :
    Function.Surjective (fderiv ℂ ((g ∘ P) ∘ a.symm) (a (J x))) := by
  let u := (a ∘ J) ∘ b.symm
  have hu : AnalyticAt ℂ u (b x) :=
    (Atlas.good_iff hb hx).mp ((good_chart ha hz).comp hJ)
  have eu : u (b x) = a (J x) := by simp only [u,Function.comp_apply,b.left_inv hx]
  have ht : AnalyticAt ℂ ((g ∘ P) ∘ a.symm) (u (b x)) := by
    rw [eu]
    exact (Atlas.good_iff ha hz).mp ((show AX.Good g (P (J x)) by rwa [he]).comp hP)
  have hr : ((g ∘ P) ∘ a.symm) ∘ u =ᶠ[𝓝 (b x)] g ∘ b.symm := by
    filter_upwards [(b.tendsto_symm hx).eventually
      (hJ.1.eventually (a.open_source.eventually_mem hz))] with v hv
    simp only [u,Function.comp_apply,a.left_inv hv,he]
  have h := hr.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ ht.differentiableAt hu.differentiableAt,eu] at h
  intro y
  obtain ⟨v,hv⟩ := hs y
  exact ⟨fderiv ℂ u (b x) v,(DFunLike.congr_fun h v).trans hv⟩

omit [T1Space X] in
theorem center_matrix (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    {U : Opens X} (a : Descent.Frame F.sheaf U) (ha : i.val.base q ∈ U) :
    ∃ B : H (r+1) → H (r+1) →L[ℂ] H m, AnalyticAt ℂ B 0 ∧ Function.Surjective (B 0) ∧
      ∀ x ∈ c.e.source, B (c.e x) (c.e x) = components s a x := by
  let x := i.val.base q
  have hg := components_good s a ha
  obtain ⟨h0,hd⟩ := tr.at_frame q a ha
  have hs := onto_via (components s a) (bx.coord x) (bx.admitted x) (bx.mem x) hg hd
    id id (AX.identity x) (AX.identity x) (fun _ => rfl) c.e c.admitted c.mem
  have ht : Function.Surjective (fderiv ℂ (components s a ∘ c.e.symm) (c.e x)) := hs
  have hc : AnalyticAt ℂ (components s a ∘ c.e.symm) (c.e x) :=
    (Atlas.good_iff c.admitted c.mem).mp hg
  have h : (components s a ∘ c.e.symm) 0 = 0 := by
    rw [← c.zero,Function.comp_apply,c.e.left_inv c.mem,h0]
  rw [c.zero] at hc ht
  obtain ⟨B,hb,he,hB⟩ := matrix_factor hc h
  refine ⟨B,hb,he.symm ▸ ht,?_⟩
  intro y hy
  rw [hB,Function.comp_apply,c.e.left_inv hy]

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.onto_via
#print axioms KT3.CI.DP.Strict.center_matrix
