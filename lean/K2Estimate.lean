import CIFormal
import FlatCharacters
import K2EstimateMixed
import K2EstimatePivot

/-! # The uniform Čech estimate for the torsion case of complete intersections -/
open CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {Y : TopCat.{0}} {J : Type} {U : J → Opens Y} {N : Edges U Torus}

open ANNS.ChapterII.Ringed AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.FlatPicard Descent Descent.Frame
variable {X : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {n r : ℕ} {D : LineAtlas i r}
namespace Cover
variable (P : Cover D n U) (cov : iSup U = ⊤)
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]

theorem torsion_character (d : ℕ)
    (ht : d • Intersection.restrictLine i (lineClass D.M D.inv) = 0) :
    d • classOf cov P.N (P.coherent cov).closed = 0 := by
  apply FlatPicard.injective A
  rw [map_zero,map_nsmul]
  change d • (AnalyticGeometry.Potentials.FlatLines.sheafI A.object
    (classOf cov (D.edges P.g P.sub) (D.closed P.g P.sub cov))) = 0
  rw [D.cls]
  exact ht

theorem torsion_period (d : ℕ)
    (ht : d • Intersection.restrictLine i (lineClass D.M D.inv) = 0) (m : ℕ) :
    classOf cov (negative P.N (m+d)) (negative_closed (P.coherent cov).closed _) =
      classOf cov (negative P.N m) (negative_closed (P.coherent cov).closed _) := by
  rw [negative_class cov (P.coherent cov).closed,
    negative_class cov (P.coherent cov).closed,add_smul,P.torsion_character cov d ht,add_zero]

theorem torsion_order_pos (d : ℕ) (hd : 0 < d)
    (ht : d • Intersection.restrictLine i (lineClass D.M D.inv) = 0) :
    0 < addOrderOf (classOf cov P.N (P.coherent cov).closed) :=
  Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (P.torsion_character cov d ht)) hd

variable [ConnectedSpace Y]

/-- The residual only has to be bounded on the intersections of the
original patches with a second, smaller cover. -/
theorem torsion_mixed_estimate (d : ℕ) (hd : 0 < d)
    (ht : d • Intersection.restrictLine i (lineClass D.M D.inv) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : J → Opens Y), (∀ j, V j ≤ U j) → iSup V = ⊤ →
      ∀ (m : ℕ) (f : J → Y → ℂ) (B : ℝ), Hol A U f → 0 ≤ B →
      (∀ j k p, p ∈ U j → p ∈ V k → ‖transition P.N j k p ^ m * f j p - f k p‖ ≤ B) →
      (classOf cov (negative P.N m) (negative_closed (P.coherent cov).closed m) = 0 →
        ∃ j p, p ∈ U j ∧ f j p = 0) →
      ∀ j p, p ∈ U j → ‖f j p‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := signed_mixed_estimate A cov (P.coherent cov).closed
    (P.torsion_order_pos cov d hd ht)
  refine ⟨C,hC,?_⟩
  intro V sub cv m f B hf hb he hc
  apply h V sub cv (-(m:ℤ)) f B hf hb
  · intro j k p hj hk
    change ‖transition (negative P.N m) j k p * f k p - f j p‖ ≤ B
    have hnorm : ‖transition P.N j k p ^ m‖ = 1 := by
      rw [norm_pow,unitary P.N j k p hj (sub k hk),one_pow]
    have hn : transition P.N j k p ^ m ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
    rw [negative_transition,inv_pow,← one_mul ‖_ - _‖,← hnorm,← norm_mul,mul_sub,
      mul_inv_cancel_left₀ hn,norm_sub_rev]
    exact he j k p hj hk
  · intro h0
    apply hc
    rw [negative_class cov (P.coherent cov).closed]
    rwa [neg_smul,natCast_zsmul] at h0

theorem torsion_estimate (d : ℕ) (hd : 0 < d)
    (ht : d • Intersection.restrictLine i (lineClass D.M D.inv) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : J → Y → ℂ) (B : ℝ), Hol A U f → 0 ≤ B →
      Residual U (transition (negative P.N m)) f B →
      (classOf cov (negative P.N m) (negative_closed (P.coherent cov).closed m) = 0 →
        ∃ j p, p ∈ U j ∧ f j p = 0) →
      ∀ j p, p ∈ U j → ‖f j p‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := signed_estimate A cov (P.coherent cov).closed
    (P.torsion_order_pos cov d hd ht)
  refine ⟨C,hC,?_⟩
  intro m f B hf hb he hc
  apply h (-(m:ℤ)) f B hf hb he
  intro h0
  apply hc
  rw [negative_class cov (P.coherent cov).closed]
  rwa [neg_smul,natCast_zsmul] at h0

end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.torsion_character
#print axioms KT3.CI.Cover.torsion_period
#print axioms KT3.CI.Cover.torsion_order_pos
#print axioms KT3.CI.Cover.torsion_mixed_estimate
#print axioms KT3.CI.Cover.torsion_estimate
