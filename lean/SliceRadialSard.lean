import SliceRadialSardChange
import SliceRadialSardFiber

/-! # The nonzero differential step of analytic Sard -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI.Sard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {n m l b : ℕ}

variable {F : H n → H m} {K : Set (H n)}

theorem nonzero (ih : ∀ a < n, ∀ b, Thin a b) (hk : IsCompact K)
    (ha : AnalyticOnNhd ℂ F K) (hc : ∀ x ∈ K, ¬ Function.Surjective (fderiv ℂ F x))
    {x : H n} (hx : x ∈ K) (hd : fderiv ℂ F x ≠ 0) :
    ∃ U ∈ 𝓝 x, interior (F '' (K ∩ U)) = ∅ := by
  obtain ⟨l,b,hl,e,φ,g,U,V,hxU,h,hφ⟩ := prescribe (ha _ hx) hd
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.source.mem_nhds hxU)
  refine ⟨Metric.closedBall x r,Metric.closedBall_mem_nhds _ hr,?_⟩
  let S := K ∩ Metric.closedBall x r
  have hS : S ⊆ U := fun _ hy => hrU hy.2
  let A := φ '' S
  let G := fun z => e (F (g z))
  have hA : IsCompact A := (hk.inter_right Metric.isClosed_closedBall).image_of_continuousOn
    (h.forward.continuousOn.mono hS)
  have hV : A ⊆ V := image_subset_iff.mpr fun _ hy => h.map (hS hy)
  have hgK (z : H l × H 1) (hz : z ∈ A) : g z ∈ K := by
    obtain ⟨y,hy,rfl⟩ := hz
    rw [h.left (hS hy)]
    exact hy.1
  have h₀ : interior (G '' A) = ∅ := by
    refine fiber_thin (ih l hl b) hA (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
    · exact (e.analyticAt _).comp ((ha _ (hgK z hz)).comp (h.backward z (hV hz)))
    · filter_upwards [h.target.mem_nhds (hV hz)] with w hw
      exact (hφ (g w)).trans (congrArg Prod.snd (h.right hw))
    · exact critical_comp e (h.backward z (hV hz)) (ha _ (hgK z hz)) (hc _ (hgK z hz))
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have he : e y ∈ interior (G '' A) := by
    rw [mem_interior_iff_mem_nhds]
    have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      simpa only [e.symm_apply_apply] using (e.symm.continuous.tendsto (e y))
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp hy)] with w hw
    obtain ⟨z,hz,he⟩ := hw
    refine ⟨φ z,⟨z,hz,rfl⟩,?_⟩
    change e (F (g (φ z))) = w
    rw [h.left (hS hz),he,e.apply_symm_apply]
  rw [h₀] at he
  exact he

end KT3.CI.Sard
end
#print axioms KT3.CI.Sard.nonzero
