import DPFlagTorsion
import DPFlagKodaira
import DPElliptic

/-! # §5. Applying the flag argument at the actual order in the Picard group -/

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

namespace KT3.CI.DP
noncomputable section

namespace Flag
open AnalyticGeometry

variable {n ℓ r : ℕ} (F : Flag n)
    [T2Space (F.level 0).X] [SecondCountableTopology (F.level 0).X]
    [CompactSpace (F.level 0).X] [ConnectedSpace (F.level 0).X]
    (b : (F.level 0).A.Pure 1)
    (hK : Nonempty (Tangent.omega b 1 ≅ (Line.trivial (F.level 0).A).sheaf))
    (hf : SpaceBundle.Flat.definition_2_123 (F.level 0).A.object (F.level 0).L.sheaf 1)
    (D : ∀ k, k < n → BlowupInput (F.level (k+1)) (k+2))
    (ho : ℓ = addOrderOf (Line.cl (F.level 0).L))

include b hK hf D ho

theorem boundary_of_order : F.Boundary ℓ where
  blowup k hk := (D k hk).vanish
  curve a ha hlt := by
    apply elliptic_power b hK (F.level 0).L hf
    intro he
    exact (Nat.not_le_of_lt (ho ▸ hlt)) (Nat.le_of_dvd ha
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he))

theorem flag_vanishing {a k : ℕ} (ha : a < ℓ) (hk : k < n) :
    Subsingleton ((F.level (k+1)).H1 a) :=
  F.vanish (F.boundary_of_order b hK hf D ho) ha k hk

theorem torsion_of_order (hℓ : 0 < ℓ)
    {s : Fin r → sec (F.level n).L.sheaf ⊤}
    {bx : (F.level n).A.Pure (1+r)} (tr : IsTransverse F.curve bx s)
    (hz : NoOtherZeros F.curve s) :
    Cartan.GlobalGeneration ((F.level n).M ℓ) ∧ RootFrames F.curve (F.level n).L ℓ ∧
      FlatNear F.curve (F.level n).L.sheaf ∧ InfiniteType F.curve s := by
  have ht := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (show addOrderOf (Line.cl (F.level 0).L) ∣ ℓ by rw [ho])
  exact F.torsion hℓ (F.boundary_of_order b hK hf D ho) ht hz
    (vanish_on_curve (L := (F.level n).L) tr)

end Flag

end
end KT3.CI.DP

#print axioms KT3.CI.DP.Flag.boundary_of_order
#print axioms KT3.CI.DP.Flag.flag_vanishing
#print axioms KT3.CI.DP.Flag.torsion_of_order
