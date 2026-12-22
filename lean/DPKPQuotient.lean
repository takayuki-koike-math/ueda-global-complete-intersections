import DPKPHilbertFunction

/-! # Dimensions after the successive equations of the base locus -/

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

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Rank-nullity for multiplication modulo earlier sections. -/
theorem quotient_step (I : Submodule ℂ V) (J : Submodule ℂ W)
    (f : V →ₗ[ℂ] W) (hf : J.comap f = I) :
    Module.finrank ℂ (W ⧸ (J ⊔ LinearMap.range f)) + Module.finrank ℂ (V ⧸ I) =
      Module.finrank ℂ (W ⧸ J) := by
  let P := J ⊔ LinearMap.range f
  have hr := (J.mkQ.comp f).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,hf,LinearMap.range_comp] at hr
  have hr' := (J.mkQ.comp P.subtype).finrank_range_add_finrank_ker
  have hP : J ≤ P := le_sup_left
  have hi : LinearMap.ker (J.mkQ.comp P.subtype) = J.comap P.subtype := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  have hd : Module.finrank ℂ ↥(J.comap P.subtype) = Module.finrank ℂ J := by
    have e := LinearMap.finrank_range_of_inj
      (f := P.subtype.comp (J.comap P.subtype).subtype)
      (P.subtype_injective.comp (J.comap P.subtype).subtype_injective)
    rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_comap_eq,
      Submodule.range_subtype,inf_eq_right.mpr hP] at e
    exact e.symm
  have he : Submodule.map J.mkQ P = Submodule.map J.mkQ (LinearMap.range f) := by
    have hz : J.map J.mkQ = ⊥ := by
      apply le_bot_iff.mp
      rw [Submodule.map_le_iff_le_comap,Submodule.comap_bot,Submodule.ker_mkQ]
    unfold P
    rw [Submodule.map_sup,hz,bot_sup_eq]
  rw [hi,hd,LinearMap.range_comp,Submodule.range_subtype,he] at hr'
  change Module.finrank ℂ (W ⧸ P) + _ = _
  have h₁ := P.finrank_quotient_add_finrank
  have h₂ := I.finrank_quotient_add_finrank
  have h₃ := J.finrank_quotient_add_finrank
  omega

theorem pair_test (I : Submodule ℂ V) (hd : Module.finrank ℂ (V ⧸ I) = 1)
    (f : V →ₗ[ℂ] ℂ × ℂ) (hf : Function.Surjective f) (hi : I ≤ LinearMap.ker f) : False := by
  have ho : Function.Surjective (I.liftQ f hi) := by
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨I.mkQ x,rfl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective ho
  simp [hd, Module.finrank_prod] at h

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.quotient_step
#print axioms KT3.CI.DP.Hilbert.pair_test
