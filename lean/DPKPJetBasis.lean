import DPKPBase

/-! # §2.1. The square Jacobian of a basis and the individual fundamental divisors -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

open KodairaEmbedding

/-- In the degree-one dimension count the Jacobian is square. Injectivity
therefore forces the local equation of every nonzero member of the
complete system to have nonvanishing differential. -/
theorem simple_of_injective {T : Stage} {r : ℕ} (b : T.A.Pure (r+2))
    (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    {p : T.X} {W : Opens T.X} (a : Frame T.L.sheaf W) (hw : p ∈ W)
    (hi : Function.Injective (fderiv ℂ (components s a ∘ (b.coord p).symm) (b.coord p p))) :
    Simple b p := by
  let D := fderiv ℂ (components s a ∘ (b.coord p).symm) (b.coord p p)
  have hs : Function.Surjective D :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective D.toLinearMap from hi)
  intro t ht
  obtain ⟨c,rfl,_⟩ := hc t
  have hne : c ≠ 0 := by
    intro hz
    apply ht
    simp [hz]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change c i ≠ 0 at hi
  let A : Fin 1 → H (r+2) := fun _ => c
  have hA : RowRank A := by
    intro y
    refine ⟨fun j => if j = i then y 0 / c i else 0,?_⟩
    funext k
    rw [Subsingleton.elim k 0]
    simp [applyMatrix_apply,A,mul_ite,mul_div_cancel₀ _ hi]
  refine ⟨W,a,hw,?_⟩
  change Function.Surjective
    (fderiv ℂ (components (combine s A) a ∘ (b.coord p).symm) (b.coord p p))
  rw [((local_formula s A a hw).comp_tendsto ((b.coord p).tendsto_symm (b.mem p))).fderiv_eq]
  exact hA.fderiv_comp hs

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.simple_of_injective
