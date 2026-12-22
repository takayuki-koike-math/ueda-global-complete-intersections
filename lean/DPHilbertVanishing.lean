import DPHilbertDimension

/-! # §2.1. The Kodaira interval for a del Pezzo polarization -/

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

variable {X : TopCat.{0}} [T2Space X] [CompactSpace X] {A : Atlas X}
    {n q k : ℕ} (b : A.Pure n) (F : HolBundle.Object A 1)
    (g : F.data.Metric) (hg : g.IsPositive)

include hg in
theorem canonical_positive (hq : 0 < q) :
    h A q (Line.cl (canonical b) + (k+1) • Line.cl F) = 0 := by
  let L := Line.power F (k+1)
  let Y := Line.tensor (canonical b) L
  let e : Y.sheaf ≅ (canonicalTwist b L).sheaf :=
    (Presentation.Tensor.iso (canonical b).data L.data).symm ≪≫
      (Modules.tensor L.sheaf).mapIso (canonicalIso b) ≪≫ omegaTensor b n L
  have hz := ModuleCat.isZero_iff_subsingleton.mp
    (theorem_2_119_pure b L _ (power_positive F g hg k) q hq)
  have : Subsingleton (Serre.Group A Y.sheaf q) := by
    constructor
    intro u v
    apply (Serre.Group.change (A:=A) q e).injective
    exact hz.elim _ _
  rw [← Line.power_class,← Line.tensor_class]
  change Module.finrank ℂ (Serre.Group A Y.sheaf q) = 0
  exact Module.finrank_zero_of_subsingleton

include hg b in
theorem negative (hq : q < n) :
    h A q (-((k+1) • Line.cl F)) = 0 := by
  rw [dual b q (n-q) (Nat.add_sub_of_le hq.le),sub_neg_eq_add]
  exact canonical_positive b F g hg (by omega)

variable {r : ℕ} (B : A.Pure (r+2))
    (he : -Line.cl (canonical B) = (r+1) • Line.cl F)
include hg he

theorem upper (j : ℕ) (hj : j < r+1) (hq : 0 < q) :
    h A q (-(j • Line.cl F)) = 0 := by
  have e : -(j • Line.cl F) = Line.cl (canonical B) + (r-j+1) • Line.cl F := by
    have h₁ := congrArg Neg.neg he
    rw [neg_neg] at h₁
    rw [h₁,show (r+1) • Line.cl F = j • Line.cl F + (r-j+1) • Line.cl F by
      rw [← add_smul,show j+(r-j+1) = r+1 by omega]]
    abel
  rw [e]
  exact canonical_positive B F g hg hq

theorem ample (hq : 0 < q) : h A q (Line.cl F) = 0 := by
  have e : Line.cl F = Line.cl (canonical B) + ((r+1)+1) • Line.cl F := by
    rw [succ_nsmul,← he,← add_assoc,add_neg_cancel,zero_add]
  rw [e]
  exact canonical_positive B F g hg hq

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.canonical_positive
#print axioms KT3.CI.DP.Hilbert.negative
#print axioms KT3.CI.DP.Hilbert.upper
#print axioms KT3.CI.DP.Hilbert.ample
