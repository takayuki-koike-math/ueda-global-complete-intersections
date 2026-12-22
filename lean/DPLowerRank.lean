import CITransverse

/-! # §2.1. Full rank from a transverse cut and full rank on its zero locus -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

variable {r : ℕ}

def first (r : ℕ) : H (r+1) →L[ℂ] H 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0

def remaining (r : ℕ) : H (r+1) →L[ℂ] H r :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ

theorem block_surj {d m : ℕ} (D : H d →L[ℂ] H (r+1)) (L : H m →L[ℂ] H d)
    (h₁ : Function.Surjective ((first r).comp D))
    (h₂ : ((first r).comp D).comp L = 0)
    (h₃ : Function.Surjective ((remaining r).comp (D.comp L))) :
    Function.Surjective D := by
  intro z
  obtain ⟨u,hu⟩ := h₁ (first r z)
  obtain ⟨v,hv⟩ := h₃ (remaining r (z - D u))
  have h0 : D (L v) 0 = 0 := congrFun (DFunLike.congr_fun h₂ v) 0
  have hu' : D u 0 = z 0 := congrFun hu 0
  refine ⟨u + L v,?_⟩
  rw [map_add]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Pi.add_apply,h0,hu',add_zero]
  have hv' : D (L v) k.succ = z k.succ - D u k.succ := congrFun hv k
  rw [Pi.add_apply,hv',add_sub_cancel]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {d m : ℕ} {f : Y → X} {y : Y}

theorem flag_rank (bx : A.Pure d) (by' : B.Pure m)
    (hf : B.RegularAt A f y) (w : X → H (r+1)) (u : X → H 1) (v : Y → H r)
    (hw : A.Good w (f y))
    (h₁ : ∀ x, u x = first r (w x))
    (h₂ : ∀ᶠ z in 𝓝 y, u (f z) = 0)
    (h₃ : ∀ᶠ z in 𝓝 y, v z = remaining r (w (f z)))
    (hU : Function.Surjective
      (fderiv ℂ (u ∘ (bx.coord (f y)).symm) (bx.coord (f y) (f y))))
    (hV : Function.Surjective
      (fderiv ℂ (v ∘ (by'.coord y).symm) (by'.coord y y))) :
    Function.Surjective
      (fderiv ℂ (w ∘ (bx.coord (f y)).symm) (bx.coord (f y) (f y))) := by
  let a := bx.coord (f y)
  let b := by'.coord y
  have ha : f y ∈ a.source := bx.mem _
  have hb : y ∈ b.source := by'.mem _
  let g := (a ∘ f) ∘ b.symm
  have hg : AnalyticAt ℂ g (b y) := (Atlas.good_iff (by'.admitted y) hb).mp
    ((Atlas.good_chart (bx.admitted _) ha).comp hf)
  have he : g (b y) = a (f y) := by simp only [g,Function.comp_apply,b.left_inv hb]
  let W := w ∘ a.symm
  have hW : AnalyticAt ℂ W (a (f y)) := (Atlas.good_iff (bx.admitted _) ha).mp hw
  let D := fderiv ℂ W (a (f y))
  let L := fderiv ℂ g (b y)
  have hr : fderiv ℂ (W ∘ g) (b y) = D.comp L := by
    rw [fderiv_comp _ (show DifferentiableAt ℂ W (g (b y)) by rw [he]; exact hW.differentiableAt)
      hg.differentiableAt,he]
  have hG : DifferentiableAt ℂ (W ∘ g) (b y) := by
    apply DifferentiableAt.comp _ _ hg.differentiableAt
    rw [he]
    exact hW.differentiableAt
  have hA := (b.tendsto_symm hb).eventually (hf.1.eventually (a.open_source.eventually_mem ha))
  apply block_surj D L
  · have h : fderiv ℂ (u ∘ a.symm) (a (f y)) = (first r).comp D := by
      rw [show u = first r ∘ w from funext h₁]
      exact ((first r).hasFDerivAt.comp _ hW.differentiableAt.hasFDerivAt).fderiv
    rwa [← h]
  · have h : (first r) ∘ (W ∘ g) =ᶠ[𝓝 (b y)] Function.const _ 0 := by
      filter_upwards [hA,(b.tendsto_symm hb).eventually h₂] with z hz hz'
      simp only [W,g,Function.comp_apply,a.left_inv hz,← h₁]
      exact hz'
    have h' := h.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ (first r).differentiableAt hG,hr,(first r).hasFDerivAt.fderiv,
      fderiv_const] at h'
    exact h'
  have h : (remaining r) ∘ (W ∘ g) =ᶠ[𝓝 (b y)] v ∘ b.symm := by
    filter_upwards [hA,(b.tendsto_symm hb).eventually h₃] with z hz hz'
    simp only [W,g,Function.comp_apply,a.left_inv hz]
    exact hz'.symm
  have h' := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (remaining r).differentiableAt hG,hr,(remaining r).hasFDerivAt.fderiv] at h'
  rwa [h']

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.block_surj
#print axioms KT3.CI.DP.Down.flag_rank
