import DPFlagStep
import DPFlagTorsion

/-! # §5. The class of the restricted line and the anticanonical identity -/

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

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open AnalyticGeometry.Potentials.FlatLines

namespace Flag

variable {n : ℕ} (F : Flag n)

def Compatible : Prop :=
  ∀ k (hk : k < n),
    Intersection.restrictLine (F.step k hk).i (Line.cl (F.level (k+1)).L) =
      Line.cl (F.level k).L

theorem ofCuts_compatible (stages : ℕ → Stage)
    (cuts : ∀ k, k < n → Cut (stages k) (stages (k+1)) (k+1)) :
    (Flag.ofCuts stages cuts).Compatible :=
  fun k hk => (cuts k hk).line

theorem restrict_level (h : F.Compatible) (k : ℕ) (hk : k ≤ n) :
    Intersection.restrictLine (F.inclusion k hk) (Line.cl (F.level k).L) =
      Line.cl (F.level 0).L := by
  induction k with
  | zero => exact Intersection.restrict_id _
  | succ k ih =>
    rw [inclusion,Intersection.restrict_comp,h k hk]
    exact ih (Nat.le_of_succ_le hk)

theorem restriction (h : F.Compatible) :
    Intersection.restrictLine F.curve (Line.cl (F.level n).L) = Line.cl (F.level 0).L :=
  F.restrict_level h n le_rfl

theorem restriction_flat (h : F.Compatible)
    (hf : SpaceBundle.Flat.definition_2_123 (F.level 0).A.object (F.level 0).L.sheaf 1) :
    SpaceBundle.Flat.definition_2_123 (F.level 0).A.object
      (FlatIdeal.pull F.curve (F.level n).L.sheaf) 1 := by
  apply (sheaf_image_iff (R := (F.level 0).A.object)
    (FramePullback.invertible (ringed F.curve) (F.level n).L.rank)).mp
  rw [← Intersection.restrict_apply F.curve (F.level n).L.rank]
  change Intersection.restrictLine F.curve (Line.cl (F.level n).L) ∈ _
  rw [F.restriction h]
  exact (sheaf_image_iff (R := (F.level 0).A.object) (F.level 0).L.rank).mpr hf

theorem non_torsion (h : F.Compatible)
    (hn : ∀ m : ℕ, 0 < m → m • Line.cl (F.level 0).L ≠ 0) :
    NonTorsion F.curve (F.level n).L.rank := by
  intro m hm
  change m • Intersection.restrictLine F.curve (Line.cl (F.level n).L) ≠ 0
  rw [F.restriction h]
  exact hn m hm

end Flag

/-- Blow-up formula and the two identities defining the polarization.
    The exponent r is dim X - 1. -/
theorem anticanonical_class {X V : TopCat.{0}} {A : Atlas X} {B : Atlas V}
    {r : ℕ} (π : A.object ⟶ B.object)
    (KX L : HolBundle.Object A 1) (KV F : HolBundle.Object B 1)
    (E : Picard.Classes A.object)
    (hK : Line.cl KX = Intersection.restrictLine π (Line.cl KV) + r • E)
    (hL : Line.cl L = Intersection.restrictLine π (Line.cl F) - E)
    (hF : -Line.cl KV = r • Line.cl F) :
    Line.cl (Line.dual KX) = Line.cl (Line.power L r) := by
  rw [Line.dual_class,Line.power_class]
  have e : -(Intersection.restrictLine π (Line.cl KV) + r • E) =
      r • (Intersection.restrictLine π (Line.cl F) - E) := by
    have h : -Intersection.restrictLine π (Line.cl KV) = r • Intersection.restrictLine π (Line.cl F) :=
      (map_neg (Intersection.restrictLine π) _).symm.trans
        ((congrArg (Intersection.restrictLine π) hF).trans (map_nsmul _ _ _))
    rw [neg_add,h,nsmul_sub,sub_eq_add_neg]
  exact (congrArg Neg.neg hK).trans (e.trans (congrArg (r • ·) hL.symm))

end
end KT3.CI.DP

#print axioms KT3.CI.DP.Flag.ofCuts_compatible
#print axioms KT3.CI.DP.Flag.restrict_level
#print axioms KT3.CI.DP.Flag.restriction
#print axioms KT3.CI.DP.Flag.restriction_flat
#print axioms KT3.CI.DP.Flag.non_torsion
#print axioms KT3.CI.DP.anticanonical_class
