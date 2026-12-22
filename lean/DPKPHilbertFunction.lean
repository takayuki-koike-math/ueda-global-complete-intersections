import DPKPNumbers

/-! # §2.1. Top difference of the section dimensions -/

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

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

/-- Only nonnegative twists enter the section ring. -/
def hilb (T : Stage) (z : ℤ) : ℂ :=
  (Module.finrank ℂ (Global (Line.power T.L z.toNat)) : ℂ)

/-- Each backward difference uses only finitely many lower twists. -/
theorem back_congr {f g : ℤ → ℂ} (e : f =ᶠ[atTop] g) (n : ℕ) :
    back n f =ᶠ[atTop] back n g := by
  induction n with
  | zero => exact e
  | succ n ih =>
    obtain ⟨k,hk⟩ := eventually_atTop.mp ih
    filter_upwards [eventually_ge_atTop (k+1)] with z hz
    rw [back, back, hk z (by omega), hk (z-1) (by omega)]

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] {r : ℕ}

/-- Kodaira vanishing identifies the Hilbert function with the Euler
characteristic already at twist zero. -/
theorem hilb_eq_chiPower (b : T.A.Pure (r+2)) (g : T.L.data.Metric)
    (hg : g.IsPositive) (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    {z : ℤ} (hz : 0 ≤ z) : hilb T z = chiPower T (r+2) z := by
  let k := z.toNat
  have e : z • Line.cl T.L = Line.cl (Line.power T.L k) := by
    rw [Line.power_class, ← natCast_zsmul, show (k : ℤ) = z from Int.toNat_of_nonneg hz]
  have van (q : ℕ) (hq : q ≠ 0) : h T.A q (Line.cl (Line.power T.L k)) = 0 := by
    have eq : Line.cl (Line.power T.L k) =
        Line.cl (Tangent.canonical b) + (r+k+1) • Line.cl T.L := by
      rw [Line.power_class, show r+k+1 = (r+1)+k by omega, add_smul, ← he,
        ← add_assoc, add_neg_cancel, zero_add]
    rw [eq]
    exact canonical_positive b T.L g hg (Nat.pos_of_ne_zero hq)
  unfold hilb chiPower
  rw [e, one_term _ (Nat.zero_le _) (fun q _ => van q), h_global, pow_zero, one_mul,
    Int.cast_natCast]

variable [SecondCountableTopology T.X] [ConnectedSpace T.X]

theorem high_difference (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1) :
    ∀ᶠ z in atTop, back (r+2) (hilb T) z = 1 := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  have e : hilb T =ᶠ[atTop] chiPower T (r+2) := by
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
    exact hilb_eq_chiPower b g hg he hz
  filter_upwards [back_congr e (r+2)] with z hz
  exact hz.trans ((leading (T := T) b g hg z).trans hd)

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.back_congr
#print axioms KT3.CI.DP.Hilbert.hilb_eq_chiPower
#print axioms KT3.CI.DP.Hilbert.high_difference
