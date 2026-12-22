import DPHilbertVanishing

/-! # §2.2. Euler characteristics in the full range used by the top difference -/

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

variable {X : TopCat.{0}} {A : Atlas X} {n : ℕ}

def euler (A : Atlas X) (n : ℕ) (D : Picard.Classes A.object) : ℤ :=
  ∑ q ∈ Finset.range (n+1), (-1 : ℤ)^q * h A q D

theorem one_term (D : Picard.Classes A.object) {k : ℕ} (hk : k ≤ n)
    (hz : ∀ q, q ≤ n → q ≠ k → h A q D = 0) :
    euler A n D = (-1 : ℤ)^k * h A k D := by
  apply Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  intro q hq hn
  rw [hz q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) hn,Nat.cast_zero,mul_zero]

variable [T2Space X] [CompactSpace X] {r : ℕ} (B : A.Pure (r+2))
    (F : HolBundle.Object A 1) (g : F.data.Metric) (hg : g.IsPositive)
    (he : -Line.cl (canonical B) = (r+1) • Line.cl F)
include hg he

theorem euler_ample : euler A (r+2) (Line.cl F) = Module.finrank ℂ (Global F) := by
  rw [one_term _ (Nat.zero_le _) (fun _ _ hq => ample F g hg B he (Nat.pos_of_ne_zero hq)),
    h_global,pow_zero,one_mul]

theorem euler_negative {j : ℕ} (hj : j < r) :
    euler A (r+2) (-((j+1) • Line.cl F)) = 0 := by
  rw [one_term _ (Nat.zero_le _)
    (fun _ _ hq => upper F g hg B he (j+1) (by omega) (Nat.pos_of_ne_zero hq)),
    negative B F g hg (by omega),Nat.cast_zero,mul_zero]

variable [ConnectedSpace X] [SecondCountableTopology X]

theorem euler_zero : euler A (r+2) 0 = 1 := by
  obtain ⟨G,hG⟩ := kahler_of_positive B F g hg
  have z (q : ℕ) (hq : q ≠ 0) : h A q 0 = 0 := by
    simpa only [zero_smul,neg_zero] using
      upper F g hg B he 0 (by omega) (Nat.pos_of_ne_zero hq)
  rw [one_term _ (Nat.zero_le _) (fun q _ => z q),trivial B G hG,pow_zero,Nat.cast_one,one_mul]

theorem euler_canonical : euler A (r+2) (-((r+1) • Line.cl F)) = (-1 : ℤ)^(r+2) := by
  obtain ⟨G,hG⟩ := kahler_of_positive B F g hg
  rw [one_term _ le_rfl (fun _ hq hn => negative B F g hg (by omega)),
    dual B (r+2) 0 rfl,← he,neg_neg,sub_self,trivial B G hG,Nat.cast_one,mul_one]

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.one_term
#print axioms KT3.CI.DP.Hilbert.euler_ample
#print axioms KT3.CI.DP.Hilbert.euler_negative
#print axioms KT3.CI.DP.Hilbert.euler_zero
#print axioms KT3.CI.DP.Hilbert.euler_canonical
