import DPBertiniOpen
import DPBertiniSard

/-! # From local perturbations to simultaneous regularity away from the base -/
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


variable (b : T.A.Pure N) (s : Fin n → sec T.L.sheaf ⊤)

def goodOn (m : ℕ) (K : Set T.X) : Set (Fin m → H n) :=
  {A | ∀ x ∈ K, RegularAt b (combine s A) x}

theorem open_goodOn (m : ℕ) {K : Set T.X} (hK : IsCompact K) :
    IsOpen (goodOn b s m K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro A h
  have hi : K ×ˢ ({A} : Set (Fin m → H n)) ⊆
      {p : T.X × (Fin m → H n) | RegularAt b (combine s p.2) p.1} := by
    rintro ⟨x,B⟩ ⟨hx,hb⟩
    change B = A at hb
    subst B
    exact h x hx
  obtain ⟨_,W,_,ho,hu,hw,hsub⟩ :=
    generalized_tube_lemma hK isCompact_singleton (regular_open b s m) hi
  exact mem_of_superset (ho.mem_nhds (hw rfl)) fun B hb x hx =>
    hsub (show (x,B) ∈ _ from ⟨hu hx,hb⟩)

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]

theorem exceptional (m : ℕ) (k : Fin n) :
    IsMeagre (goodOn b s m (Strict.zeroSet s k)ᶜ)ᶜ := by
  let S := {p : T.X × (Fin m → H n) | p.1 ∉ Strict.zeroSet s k ∧
      ¬ RegularAt b (combine s p.2) p.1}
  have hm : IsMeagre (Prod.snd '' S) := by
    apply Sard.local_meagre
    rintro p ⟨hp,_⟩
    obtain ⟨K,hk,hc,hs⟩ := exists_mem_nhds_isClosed_subset
      ((Strict.zero_closed s k).isOpen_compl.mem_nhds hp)
    have hd : Dense (goodOn b s m K) :=
      by
        have hh := dense_away b s k m
        apply hh.mono
        intro B hB x hx
        exact hB x (hs hx)
    have hr := residual_of_dense_open (open_goodOn b s m hc.isCompact) hd
    have hm' : IsMeagre (goodOn b s m K)ᶜ := by
      change (goodOn b s m K)ᶜᶜ ∈ residual _
      rwa [compl_compl]
    refine ⟨Prod.fst ⁻¹' K,continuousAt_fst hk,hm'.mono ?_⟩
    rintro _ ⟨q,⟨⟨_,hn⟩,hq⟩,rfl⟩
    exact fun h => hn (h q.1 hq)
  apply hm.mono
  intro A hA
  change ¬ ∀ x ∈ (Strict.zeroSet s k)ᶜ, RegularAt b (combine s A) x at hA
  push Not at hA
  obtain ⟨x,hx,hn⟩ := hA
  exact ⟨(x,A),⟨hx,hn⟩,rfl⟩

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.open_goodOn
#print axioms KT3.CI.DP.Down.Bertini.exceptional
