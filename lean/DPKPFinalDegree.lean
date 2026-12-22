import DPKPParts

/-! # §2.1. Degree one on the last quotient of the section ring -/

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

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] {n : ℕ}

theorem quotient_difference (s : Fin n → sec T.L.sheaf ⊤) (h : RegularCuts s)
    (j : ℕ) (hj : j ≤ n) : ∀ᶠ k : ℕ in atTop,
    (quotientDim s j k : ℂ) = back j (hilb T) k := by
  induction j with
  | zero =>
    exact Eventually.of_forall fun k => by rw [quotient_zero,back,hilb,Int.toNat_natCast]
  | succ j ih =>
    obtain ⟨u,hu⟩ := eventually_atTop.mp (ih (by omega))
    obtain ⟨v,hv⟩ := eventually_atTop.mp (quotient_succ s h ⟨j,hj⟩)
    filter_upwards [eventually_ge_atTop (u+v+1)] with k hk
    cases k with
    | zero => omega
    | succ k =>
      have e : quotientDim s (j+1) (k+1) + quotientDim s j k =
          quotientDim s j (k+1) := hv k (by omega)
      rw [back,show ((k+1 : ℕ) : ℤ) - 1 = k by omega,← hu _ (by omega),← hu _ (by omega)]
      exact eq_sub_iff_add_eq.mpr (by exact_mod_cast e)

variable [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd in
theorem degree_one_quotient (s : Fin (r+2) → sec T.L.sheaf ⊤) (h : RegularCuts s) :
    ∀ᶠ k in atTop, quotientDim s (r+2) k = 1 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (high_difference b hm hp he hd)
  filter_upwards [quotient_difference s h _ le_rfl,eventually_ge_atTop a.toNat] with k hk hk'
  have e : (quotientDim s (r+2) k : ℂ) = 1 := hk.trans (ha _ (by omega))
  exact_mod_cast e

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.quotient_difference
#print axioms KT3.CI.DP.Hilbert.degree_one_quotient
