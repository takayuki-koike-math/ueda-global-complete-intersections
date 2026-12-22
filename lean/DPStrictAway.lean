import DPStrict
/-! # §2.2. The pullback off the exceptional fiber retains full rank -/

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

namespace KT3.CI.DP.Strict
noncomputable section

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed Descent

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {r : ℕ} {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin r → Descent.Frame.sec M ⊤} {W : Opens X} {x : X}

variable [T1Space X] {q y : Y} (c : Center AX (i.val.base q) r)
    {z : c.space}

theorem pull_surj (bx : AX.Pure (1+r)) (tr : IsTransverse i bx s)
    (hp : c.proj z ≠ i.val.base q) (hy : c.proj z = i.val.base y)
    (a : Descent.Frame M W) (hw : c.proj z ∈ W)
    {m : ℕ} (d : OpenPartialHomeomorph c.space (H m))
    (hd : c.atlas.Admits ⟨m,d⟩) (hz : z ∈ d.source) :
    Function.Surjective (fderiv ℂ ((components s a ∘ c.proj) ∘ d.symm) (d z)) := by
  have hf : c.outer.symm (c.proj z) = z := c.outer.left_inv (c.in_outer.mpr hp)
  let b := bx.coord (c.proj z)
  have hb : c.proj z ∈ b.source := bx.mem _
  have ht : Function.Surjective (fderiv ℂ (components s a ∘ b.symm) (b (c.proj z))) := by
    unfold b
    rw [hy]
    exact (tr.at_frame y a (hy ▸ hw)).2
  have hg : AX.Good (d ∘ c.outer.symm) (c.proj z) :=
    (good_chart hd (show c.outer.symm (c.proj z) ∈ d.source by rwa [hf])).comp (c.lift_outside hp)
  let g := (d ∘ c.outer.symm) ∘ b.symm
  have ha : AnalyticAt ℂ g (b (c.proj z)) :=
    (Atlas.good_iff (bx.admitted _) hb).mp hg
  have he : g (b (c.proj z)) = d z := by
    simp only [g,Function.comp_apply,b.left_inv hb,hf]
  let F := (components s a ∘ c.proj) ∘ d.symm
  have hh : AnalyticAt ℂ F (g (b (c.proj z))) := by
    rw [he]
    exact (Atlas.good_iff hd hz).mp ((components_good s a hw).comp (c.regular z))
  have hr : F ∘ g =ᶠ[𝓝 (b (c.proj z))] components s a ∘ b.symm := by
    filter_upwards [(b.tendsto_symm hb).eventually
      ((c.lift_outside hp).1.eventually (d.open_source.eventually_mem
        (show c.outer.symm (c.proj z) ∈ d.source by rwa [hf])))] with v hv
    simp only [F,g,Function.comp_apply,d.left_inv hv,c.proj_outer]
  have h := hr.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hh.differentiableAt ha.differentiableAt,he] at h
  intro u
  obtain ⟨v,hv⟩ := ht u
  exact ⟨fderiv ℂ g (b (c.proj z)) v,(DFunLike.congr_fun h v).trans hv⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.pull_surj
