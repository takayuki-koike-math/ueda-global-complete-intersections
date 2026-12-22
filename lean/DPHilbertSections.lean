import DPHilbertPolynomial

/-! # §2.2. Basis of the complete linear system in sheaf coordinates -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open ComplexTangent
variable {T : Stage} [T2Space T.X] [CompactSpace T.X] {n : ℕ}

omit [T2Space T.X] [CompactSpace T.X] in
theorem coordinates (B : Module.Basis (Fin n) ℂ (Global T.L))
    (c : H n) :
    T.L.data.fromSheaf ⊤ (∑ k, T.A.object.scalar (c k) •
      (T.L.data.fromSheaf ⊤).symm (B k)) = B.equivFun.symm c := by
  rw [map_sum, Module.Basis.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro k _
  change c k • (T.L.data.fromSheaf ⊤) ((T.L.data.fromSheaf ⊤).symm (B k)) = _
  rw [AddEquiv.apply_symm_apply]

theorem sections_of_finrank (hd : Module.finrank ℂ (Global T.L) = n) :
    ∃ s : Fin n → sec T.L.sheaf ⊤, ∀ t : sec T.L.sheaf ⊤,
      ∃! c : H n, t = ∑ k, T.A.object.scalar (c k) • s k := by
  let _ := finite_global T.L
  let B := (Module.finBasis ℂ (Global T.L)).reindex (finCongr hd)
  refine ⟨fun k => (T.L.data.fromSheaf ⊤).symm (B k),fun t => ?_⟩
  refine ⟨B.equivFun (T.L.data.fromSheaf ⊤ t),?_,?_⟩
  · apply (T.L.data.fromSheaf ⊤).injective
    rw [coordinates B,LinearEquiv.symm_apply_apply]
  intro c hc
  apply B.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,← coordinates B,← hc]

variable [ConnectedSpace T.X] [SecondCountableTopology T.X] {r : ℕ}
    (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S:=T) b = 1) (hP : PolynomialComparison (T:=T) b)

include hm hp he hd hP in
theorem sections :
    ∃ s : Fin (r+2) → sec T.L.sheaf ⊤, ∀ t : sec T.L.sheaf ⊤,
      ∃! c : H (r+2), t = ∑ k, T.A.object.scalar (c k) • s k :=
  sections_of_finrank (dimension b hm hp he hd hP)

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.coordinates
#print axioms KT3.CI.DP.Hilbert.sections_of_finrank
#print axioms KT3.CI.DP.Hilbert.sections
