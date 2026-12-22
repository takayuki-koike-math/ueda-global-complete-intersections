import ANNS.ChapterIII.FiberPeriodicDistance
import ANNS.ChapterIII.FiberUnitaryPowers

/-! # Uniform inverse bound for signed tensor powers of a finite order character

The degree need not be positive. In each resonant degree one zero is
enough to remove the kernel. The zero can occur on any patch. -/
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

open FiberExpansion FiberExpansion.Overlap
attribute [local instance] Cech.realModule
variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]

theorem signed_estimate (A : Atlas Y) (cov : iSup U = ⊤) (cl : Cech.Closed N)
    (ht : 0 < addOrderOf (classOf cov N cl)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (f : J → Y → ℂ) (B : ℝ), Hol A U f → 0 ≤ B →
      Residual U (transition (m • N)) f B →
      (m • classOf cov N cl = 0 → ∃ j p, p ∈ U j ∧ f j p = 0) →
      ∀ j p, p ∈ U j → ‖f j p‖ ≤ C * B := by
  have cv : ∀ p, ∃ j, p ∈ U j := fun p => Opens.mem_iSup.mp (by rw [cov]; trivial)
  obtain ⟨H,hH,a⟩ := anchored A cv
  obtain ⟨K,hK,k⟩ := euclidean A cov (coordinates A).larger
  obtain ⟨L,hL,l⟩ := periodic_bound A (classOf cov N cl) ht
  refine ⟨max H (L*K),hH.trans_le (le_max_left _ _),?_⟩
  intro m f B hf hb he hc j p hp
  by_cases h : m • classOf cov N cl = 0
  · exact (a _ f B (unitary _) hf hb he (hc h) j p hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  have hn := l m (mt addOrderOf_dvd_iff_zsmul_eq_zero.mp h)
  obtain ⟨hd,hd'⟩ := (residual_iff hb).mp he
  obtain ⟨hs,hs'⟩ := k _ (closed_power cl m) f hf hd
  rw [class_power cov cl m,distance_signed] at hs'
  let δ := distanceSequence A (classOf cov N cl) m.natAbs
  have e : δ * supNorm U f ≤ K * B := hs'.trans (mul_le_mul_of_nonneg_left hd' hK.le)
  calc
    _ ≤ supNorm U f := norm_le_sup hs hp
    _ ≤ L * δ * supNorm U f := le_mul_of_one_le_left (norm_nonneg' hs) hn
    _ = L * (δ * supNorm U f) := mul_assoc _ _ _
    _ ≤ L * (K*B) := mul_le_mul_of_nonneg_left e hL.le
    _ = L*K*B := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb

end
end KT3.CI
#print axioms KT3.CI.signed_estimate
