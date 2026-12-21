import ANNS.ChapterIII.ManifoldIdentity

/-! # Rigidity of norms locally represented by holomorphic functions -/

open Filter TopologicalSpace Set
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Cartan.Boundary.Concavity
open scoped Classical Topology
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    {A : Atlas Y} {v : Y → ℝ}

theorem norm_rigidity (h : ∀ y, ∃ f : Y → ℂ, A.Good f y ∧ ∀ᶠ z in 𝓝 y, v z = ‖f z‖) :
    ∃ C, ∀ y, v y = C := by
  have hv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨f,hf,e⟩ := h y
    exact hf.continuousAt.norm.congr (EventuallyEq.symm e)
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuousOn
  have cl : IsClopen {x | v x = v p} := by
    refine ⟨isClosed_eq hv continuous_const,isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    change v y = v p at hy
    obtain ⟨f,hf,e⟩ := h y
    have m : IsLocalMax (norm ∘ f) y := by
      filter_upwards [e] with z hz
      change ‖f z‖ ≤ ‖f y‖
      rw [← hz,← e.self_of_nhds,hy]
      exact hp (mem_univ _)
    filter_upwards [e,peak_near hf m] with z hz he
    rw [hz,show f z = f y from he,← e.self_of_nhds,hy]
  refine ⟨v p,fun y => ?_⟩
  exact show y ∈ {x | v x = v p} from (cl.eq_univ ⟨p,rfl⟩).symm ▸ mem_univ y

theorem norm_local_constant
    (h : ∀ y, ∃ f : Y → ℂ, A.Good f y ∧ ∀ᶠ z in 𝓝 y, v z = ‖f z‖)
    {f : Y → ℂ} {p : Y} (hf : A.Good f p) (he : ∀ᶠ y in 𝓝 p, v y = ‖f y‖) :
    ∀ᶠ y in 𝓝 p, f y = f p := by
  obtain ⟨C,hC⟩ := norm_rigidity h
  apply peak_near hf
  filter_upwards [he] with z hz
  change ‖f z‖ ≤ ‖f p‖
  rw [← hz,← he.self_of_nhds,hC,hC]

end
end KT3.CI
#print axioms KT3.CI.norm_rigidity
#print axioms KT3.CI.norm_local_constant
