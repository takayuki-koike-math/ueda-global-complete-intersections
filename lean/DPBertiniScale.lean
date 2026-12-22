import DPBertiniComplete

/-! # Independence of the projective representatives -/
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

open AnalyticGeometry
namespace Bertini

variable {T : Stage} {n m r N : ℕ} {x : T.X} {U : Opens T.X}


open scoped LinearAlgebra.Projectivization

theorem row_scale {A B : Fin m → H n} (hA : ∀ i, A i ≠ 0) (hB : ∀ i, B i ≠ 0)
    (e : ∀ i, Projectivization.mk ℂ (A i) (hA i) = Projectivization.mk ℂ (B i) (hB i)) :
    ∃ u : Fin m → ℂ, (∀ i, u i ≠ 0) ∧ ∀ i, B i = u i • A i := by
  choose u hu using fun i => (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (e i).symm
  refine ⟨u,fun i he => hB i ?_,fun i => (hu i).symm⟩
  rw [← hu i,he,zero_smul]

theorem scale_regular {b : T.A.Pure N} {s : Fin n → sec T.L.sheaf ⊤}
    {A B : Fin m → H n} {u : Fin m → ℂ}
    (hu : ∀ i, u i ≠ 0) (e : ∀ i, B i = u i • A i)
    (hr : RegularAt b (combine s A) x) : RegularAt b (combine s B) x := by
  let D : Fin m → H m := fun i j => if j = i then u i else 0
  have hd (v : H m) (i : Fin m) : applyMatrix D v i = u i * v i := by
    simp [applyMatrix_apply,D,ite_mul]
  have ho : RowRank D := by
    intro y
    refine ⟨fun i => y i / u i,?_⟩
    funext i
    rw [hd,mul_div_cancel₀ _ (hu i)]
  obtain ⟨W,a,hw,h⟩ := hr
  have he : components (combine s B) a =ᶠ[𝓝 x] applyMatrix D ∘ components (combine s A) a := by
    filter_upwards [W.isOpen.eventually_mem hw] with y hy
    funext i
    rw [Function.comp_apply,hd,combination _ _ a hy,combination _ _ a hy,e,
      Finset.mul_sum]
    simp [mul_assoc]
  refine ⟨W,a,hw,fun hz => ?_⟩
  have hz' : components (combine s A) a x = 0 := by
    rw [he.eq_of_nhds,Function.comp_apply] at hz
    funext i
    have h0 := congrFun hz i
    rw [hd] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hu i)
  rw [(he.comp_tendsto ((b.coord x).tendsto_symm (b.mem x))).fderiv_eq]
  exact ho.fderiv_comp (h hz')

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.row_scale
#print axioms KT3.CI.DP.Down.Bertini.scale_regular
