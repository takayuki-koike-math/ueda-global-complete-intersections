import DPEllipticFlat
import DPEllipticSerre

/-! # §5. Curve input for the flag and the non-torsion case

For a positive power below the torsion order and for every negative
power in the non-torsion case, the obstruction group in degree one
vanishes by Serre duality and the flat-line section theorem.
-/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open AnalyticGeometry
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) (hK : Nonempty (Tangent.omega b 1 ≅ (Line.trivial A).sheaf))
    (L : HolBundle.Object A 1) (flat : SpaceBundle.Flat.definition_2_123 A.object L.sheaf 1)

include b hK flat

theorem elliptic_vanish (hn : Line.cl L ≠ 0) :
    Subsingleton (Serre.Group A L.sheaf 1) := by
  apply elliptic_serre b L hK
  apply flat_h0 _ (flat_dual L flat)
  rw [Line.dual_class,neg_ne_zero]
  exact hn

theorem elliptic_power {a : ℕ} (hn : a • Line.cl L ≠ 0) :
    Subsingleton (Serre.Group A (Line.power L a).sheaf 1) := by
  apply elliptic_vanish b hK _ (flat_power L flat a)
  rwa [Line.power_class]

theorem elliptic_negative {a : ℕ} (hn : a • Line.cl L ≠ 0) :
    Subsingleton (Serre.Group A (Line.power (Line.dual L) a).sheaf 1) := by
  apply elliptic_power b hK _ (flat_dual L flat)
  rwa [Line.dual_class,smul_neg,neg_ne_zero]

theorem elliptic_zpow_neg {a : ℕ} (hn : a • Line.cl L ≠ 0) :
    Subsingleton (Serre.Group A (Line.zpower L (-(a : ℤ))).sheaf 1) := by
  cases a with
  | zero => exact (hn (zero_smul _ _)).elim
  | succ a => exact elliptic_negative b hK L flat hn

end
end KT3.CI.DP
#print axioms KT3.CI.DP.elliptic_vanish
#print axioms KT3.CI.DP.elliptic_power
#print axioms KT3.CI.DP.elliptic_negative
#print axioms KT3.CI.DP.elliptic_zpow_neg
