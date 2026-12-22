import ANNS.ChapterIII.PicardTorusTheorem

/-! # The inverse branch at the trivial class in Lemma 2.2 -/
open scoped Topology
namespace KT3.CI.Deformation

theorem local_inverse {U : Type*} {V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [Zero U] [Zero V] {f : U → V} (hf : IsLocalHomeomorph f) (hz : f 0 = 0) :
    ∃ B ∈ 𝓝 (0 : U), ∃ W ∈ 𝓝 (0 : V), ∃ η : V → U, η 0 = 0 ∧ ContinuousAt η 0 ∧
      (∀ y ∈ W, η y ∈ B ∧ f (η y) = y) ∧ (∀ x ∈ B, η (f x) = x) := by
  let e := hf.localInverseAt 0
  have hB : (0 : U) ∈ e.target := hf.self_mem_localInverseAt_target
  have he : (e.symm : U → V) = f := hf.localInverseAt_symm 0
  have h₀ : e.symm 0 = 0 := (congrFun he 0).trans hz
  have hW : (0 : V) ∈ e.source := h₀ ▸ e.map_target hB
  refine ⟨e.target,e.open_target.mem_nhds hB,e.source,e.open_source.mem_nhds hW,
    e,?_,e.continuousAt hW,fun y hy => ⟨e.map_source hy,?_⟩,fun x hx => ?_⟩
  · exact (congrArg e h₀.symm).trans (e.right_inv hB)
  · exact (congrFun he (e y)).symm.trans (e.left_inv hy)
  · exact (congrArg e (congrFun he x).symm).trans (e.right_inv hx)

end KT3.CI.Deformation
#print axioms KT3.CI.Deformation.local_inverse
