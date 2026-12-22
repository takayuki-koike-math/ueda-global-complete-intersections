import DPBertiniSections
import DPGenericMatrix

/-! # Surjective first jets from smoothness of the individual members at a base point -/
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


variable {T : Stage} {n N : ℕ}

/-- Test surjectivity by composing with every nonzero linear form. -/
theorem onto_of_rows (D : H N →L[ℂ] H n)
    (h : ∀ c : H n, c ≠ 0 → Function.Surjective
      ((applyMatrix (fun _ : Fin 1 => c)).comp D)) :
    Function.Surjective D := by
  intro y
  by_contra hn
  let V := LinearMap.range D.toLinearMap
  have hy : V.mkQ y ≠ 0 := fun hz => hn ((Submodule.Quotient.mk_eq_zero V).mp hz)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_ne_zero ℂ hy
  let e := Pi.basisFun ℂ (Fin n)
  let c : H n := fun k => u (V.mkQ (e k))
  have hc (v : H n) : applyMatrix (fun _ : Fin 1 => c) v 0 = u (V.mkQ v) := by
    have he := congrArg (fun x => u (V.mkQ x)) ((Pi.basisFun ℂ (Fin n)).sum_repr v)
    simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] at he
    rw [applyMatrix_apply]
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans he
  have hne : c ≠ 0 := by
    intro hz
    apply hu
    rw [← hc,applyMatrix_apply,hz]
    simp
  obtain ⟨x,hx⟩ := h c hne (fun _ => 1)
  have ho : V.mkQ (D x) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr ⟨x,rfl⟩
  have hv : applyMatrix (fun _ : Fin 1 => c) (D x) 0 = 1 := congrFun hx 0
  rw [hc,ho,map_zero] at hv
  exact zero_ne_one hv

theorem jet_surjective (b : T.A.Pure N) (s : Fin n → sec T.L.sheaf ⊤)
    {x : T.X} {W : Opens T.X} (a : Frame T.L.sheaf W) (hx : x ∈ W)
    (h : ∀ c : H n, c ≠ 0 → Function.Surjective
      (fderiv ℂ (components (combine s (fun _ : Fin 1 => c)) a ∘ (b.coord x).symm) (b.coord x x))) :
    Function.Surjective (fderiv ℂ (components s a ∘ (b.coord x).symm) (b.coord x x)) := by
  apply onto_of_rows
  intro c hc
  let A : Fin 1 → H n := fun _ => c
  let f := components s a ∘ (b.coord x).symm
  have hf : AnalyticAt ℂ f (b.coord x x) :=
    (Atlas.good_iff (b.admitted x) (b.mem x)).mp (components_good s a hx)
  have he : components (combine s A) a ∘ (b.coord x).symm =ᶠ[𝓝 (b.coord x x)]
      applyMatrix A ∘ f := by
    filter_upwards [((b.coord x).tendsto_symm (b.mem x)).eventually
      (W.isOpen.eventually_mem hx)] with z hz
    funext i
    exact combination s A a hz i
  have hs := h c hc
  rw [he.fderiv_eq,((applyMatrix A).hasFDerivAt.comp _ hf.differentiableAt.hasFDerivAt).fderiv] at hs
  exact hs

theorem jet_surjective_frames (b : T.A.Pure (N+1)) (s : Fin n → sec T.L.sheaf ⊤)
    {x : T.X} {W : Opens T.X} (a : Frame T.L.sheaf W) (hx : x ∈ W)
    (hz : components s a x = 0)
    (h : ∀ c : H n, c ≠ 0 → ∃ (V : Opens T.X) (e : Frame T.L.sheaf V),
      x ∈ V ∧ Function.Surjective
        (fderiv ℂ (components (combine s (fun _ : Fin 1 => c)) e ∘ (b.coord x).symm) (b.coord x x))) :
    Function.Surjective (fderiv ℂ (components s a ∘ (b.coord x).symm) (b.coord x x)) := by
  apply jet_surjective b s a hx
  intro c hc
  obtain ⟨V,e,he,hd⟩ := h c hc
  refine components_surj _ a e b hx he ?_ hd
  funext i
  rw [combination _ _ _ he,components_change s e a he hx,hz,smul_zero]
  simp

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.onto_of_rows
#print axioms KT3.CI.DP.Down.Bertini.jet_surjective
#print axioms KT3.CI.DP.Down.Bertini.jet_surjective_frames
