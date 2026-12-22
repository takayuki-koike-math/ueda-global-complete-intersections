import DPTRealizePairImage

/-! # §2.2. Identifying regularity of the first three multiplication maps -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Down.Bertini KT3.CI.DP.Hilbert.Graded


variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    (s : Fin 3 → sec T.L.sheaf ⊤)

theorem reg_one [SecondCountableTopology T.X] [ConnectedSpace T.X] (hc : Complete s) :
    Regular (system T) ⊥ 1 (coordSec (s 0)) := by
  let c : H 3 := fun i => if i = 0 then 1 else 0
  have hne : c ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h₀ : s 0 ≠ 0 := by
    simpa [c,ite_smul] using hc.nonzero hne
  rintro k _ ⟨u,rfl⟩ hu
  change coordSec (s 0) * encode T k u = 0 at hu
  rw [← encode_times] at hu
  have hz := encode_injective T (k+1) (hu.trans (map_zero _).symm)
  have he := times_injective (s 0) h₀ k (hz.trans (map_zero _).symm)
  change encode T k u = 0
  rw [he,map_zero]

theorem reg_two (h : ∀ k, ∀ u : Rk T k, times (s 1) k u ∈ part s 1 (k+1) → u ∈ part s 1 k) :
    Regular (system T) (oneCut s) 1 (coordSec (s 1)) := by
  rw [oneCut_image]
  rintro k _ ⟨u,rfl⟩ hu
  rw [← encode_times] at hu
  obtain ⟨v,hv,he⟩ := hu
  exact ⟨u,h k u ((encode_injective T _ he) ▸ hv),rfl⟩

theorem reg_three (h : Regular (system T) (twoCut s) 1 (coordSec (s 2))) :
    ∀ k, ∀ u : Rk T k, times (s 2) k u ∈ part s 2 (k+1) → u ∈ part s 2 k := by
  rw [twoCut_image] at h
  intro k u hu
  have he := h k (encode T k u) ⟨u,rfl⟩ ⟨_,hu,encode_times (s 2) k u⟩
  obtain ⟨v,hv,hv'⟩ := he
  exact (encode_injective T _ hv') ▸ hv

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.reg_one
#print axioms KT3.CI.DP.Hilbert.Third.reg_two
#print axioms KT3.CI.DP.Hilbert.Third.reg_three
