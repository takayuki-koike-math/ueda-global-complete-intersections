import K2EstimateOrbit

/-! # A bound on mixed overlaps controls all overlaps -/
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

open FiberExpansion

theorem mixed_residual {V : J → Opens Y} (sub : ∀ j, V j ≤ U j)
    (cv : iSup V = ⊤) (cl : Cech.Closed N)
    {f : J → Y → ℂ} {B : ℝ}
    (h : ∀ j k p, p ∈ U j → p ∈ V k → ‖transition N j k p * f k p - f j p‖ ≤ B) :
    Residual U (transition N) f (2 * B) := by
  intro j k p hj hk
  obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (show p ∈ iSup V by rw [cv]; trivial)
  have e : transition N j k p * transition N k l p = transition N j l p := by
    rw [transition,transition,transition,← point_add,Transition.value_add _ cl _ _ _ _ hj hk (sub l hl)]
  have t : transition N j k p * f k p - f j p =
      (transition N j l p * f l p - f j p) -
      transition N j k p * (transition N k l p * f l p - f k p) := by
    rw [← e]
    ring
  rw [t,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h j l p hj hl) ?_)
  rw [norm_mul,unitary N j k p hj hk,one_mul]
  exact h k l p hk hl

variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]

/-- The same constant works for every inner shrinking of a given cover. -/
theorem signed_mixed_estimate (A : Atlas Y) (cov : iSup U = ⊤) (cl : Cech.Closed N)
    (ht : 0 < addOrderOf (classOf cov N cl)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : J → Opens Y), (∀ j, V j ≤ U j) → iSup V = ⊤ →
      ∀ (m : ℤ) (f : J → Y → ℂ) (B : ℝ), Hol A U f → 0 ≤ B →
      (∀ j k p, p ∈ U j → p ∈ V k →
        ‖transition (m • N) j k p * f k p - f j p‖ ≤ B) →
      (m • classOf cov N cl = 0 → ∃ j p, p ∈ U j ∧ f j p = 0) →
      ∀ j p, p ∈ U j → ‖f j p‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := signed_estimate A cov cl ht
  refine ⟨C * 2,by positivity,?_⟩
  intro V sub cv m f B hf hb he hc j p hp
  rw [mul_assoc]
  exact h m f _ hf (by positivity) (mixed_residual sub cv (closed_power cl m) he) hc j p hp

end
end KT3.CI
#print axioms KT3.CI.mixed_residual
#print axioms KT3.CI.signed_mixed_estimate
