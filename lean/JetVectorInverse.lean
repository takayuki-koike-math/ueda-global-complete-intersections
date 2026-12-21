import JetVector
import JetVectorInverseLocal

/-! # Holomorphic inversion on a fixed patch and truncations with fixed first jet -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}



theorem inverse_patch {V : Opens Y} {u : PatchMap ι Y} (hu : Tangent A V u) :
    ∃ v : PatchMap ι Y, Tangent A V v ∧
      ∀ p, p ∈ V → ∀ᶠ z in 𝓝 (0 : ι → ℂ), u p (v p z) = z ∧ v p (u p z) = z := by
  let v : PatchMap ι Y := fun p => reverseFiber (u p)
  have h (p : Y) (hp : p ∈ V) :
      Regular A v p ∧ v p 0 = 0 ∧
      HasFDerivAt (v p) (ContinuousLinearMap.id ℂ (ι → ℂ)) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ι → ℂ), u p (v p z) = z ∧ v p (u p z) = z := by
    obtain ⟨ha,hz,hd⟩ := hu p hp
    let c := (A.chart p).e
    have he : (fun z => localMap A p u (c p,z)) = u p := by
      funext z
      change u (c.symm (c p)) z = u p z
      rw [c.left_inv (A.mem p)]
    have h₀ : localMap A p u (c p,0) = 0 := (congrFun he 0).trans hz
    have hd' : HasFDerivAt (fun z => localMap A p u (c p,z))
        (ContinuousLinearMap.id ℂ (ι → ℂ)) 0 := by rwa [he]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inverse_local (u := localMap A p u) (p := c p) ha h₀ hd'
    rw [he] at h₂ h₃ h₄
    refine ⟨h₁,h₂,h₃,?_⟩
    filter_upwards [h₄] with z h
    exact ⟨(congrFun he _).symm.trans h.1,
      (congrArg (v p) (congrFun he z).symm).trans h.2⟩
  exact ⟨v,fun p hp => ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2.1⟩,
    fun p hp => (h p hp).2.2.2⟩

theorem part_tangent {V : Opens Y} {b : Y → Blocks ι} (m : ℕ)
    (h : ∀ p, p ∈ V → ∀ d, ∀ a, A.Good (fun y => b y d a) p) :
    Tangent A V (fun p => part (b p) m) := by
  intro p hp
  let c := (A.chart p).e
  let B (d : ℕ) (x : ComplexTangent.H (A.chart p).dim) := b (c.symm x) d
  have hb (d : ℕ) (_ : d < m) (a : Entries ι d) :
      AnalyticAt ℂ (fun x => B d x a) (c p) := h p hp d a
  obtain ⟨ha,hd⟩ := JetInverse.vectorCorrection_regular hb
  have he : (fun z => JetInverse.vectorCorrection B m (c p,z)) =
      fun z => JetInverse.vectorCorrection (fun d (_ : ℂ) => b p d) m (0,z) := by
    funext z l
    rw [JetInverse.vectorCorrection_apply,JetInverse.vectorCorrection_apply]
    simp only [B,c.left_inv (A.mem p)]
  refine ⟨?_,?_,?_⟩
  · have e : localMap A p (fun y => part (b y) m) =
        fun z => z.2 + JetInverse.vectorCorrection B m z := by
      funext z l
      rw [localMap,part_apply,Pi.add_apply,JetInverse.vectorCorrection_apply]
    rw [Regular,e]
    exact analyticAt_snd.add ha
  · change part (b p) m 0 = 0
    rw [part,JetInverse.vectorCorrection_zero,add_zero]
  · have hright : HasFDerivAt (fun z => JetInverse.vectorCorrection B m (c p,z))
        (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) 0 := by
      have d := hd.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) (c p) (0 : ι → ℂ))
      simp only [ContinuousLinearMap.zero_comp] at d
      exact d
    rw [he] at hright
    have hh := (hasFDerivAt_id (𝕜 := ℂ) (0 : ι → ℂ)).add hright
    rw [add_zero] at hh
    exact hh

end
end KT3.VectorJet

#print axioms KT3.VectorJet.inverse_patch
#print axioms KT3.VectorJet.part_tangent
