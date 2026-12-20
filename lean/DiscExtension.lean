import SmoothBallExtension
import NormalCircle
import Mathlib.Analysis.Complex.Basic

/-! # Normal discs from coordinates given only near the zero section -/
namespace KT3.Normal.Disc
open Set Function

variable {X : Type} [TopologicalSpace X] {r R : ℝ}
    (w : X → ℂ → ℂ) (D : X → ℂ → (ℂ →L[ℝ] ℂ)) (a : X → ℂ)

theorem exists_extension_on (hr : 0 < r) (hlt : r < R)
    (hz : ∀ x, w x 0 = 0)
    (hd : ∀ x z, ‖z‖ < R → HasFDerivAt (w x) (D x z) z)
    (hc : ContinuousOn (uncurry D) (univ ×ˢ Metric.ball 0 R))
    (ha : ∀ x, a x ≠ 0) (hl : ∀ x z, D x 0 z = a x * z)
    (hs : ∀ x z, z ≠ 0 → ‖z‖ < R → w x z ≠ 0) :
    ∃ C : Disc X, C.R = r ∧ C.first = a ∧
      ∀ x z, ‖z‖ ≤ C.R → C.w x z = w x z ∧ C.D x z = D x z := by
  obtain ⟨v,A,hv,hA,he⟩ := ANNS.SmoothBall.exists_extension hr hlt w D hd hc
  have he₀ (x : X) := he x 0 (by simpa using hr.le)
  let C : Disc X := {
    w := v
    D := A
    zero := fun x => (he₀ x).1.trans (hz x)
    deriv := hv
    cont := hA
    first := a
    transverse := ha
    linear := fun x z => by rw [(he₀ x).2,hl]
    R := r
    pos := hr
    simple := fun x z hn hb => by rw [(he x z hb).1]; exact hs x z hn (hb.trans_lt hlt) }
  exact ⟨C,rfl,rfl,he⟩

/-- A common half-radius suffices over an arbitrary topological parameter space. -/
theorem exists_extension (hR : 0 < R)
    (w : X → ℂ → ℂ) (D : X → ℂ → (ℂ →L[ℝ] ℂ)) (a : X → ℂ)
    (hz : ∀ x, w x 0 = 0)
    (hd : ∀ x z, ‖z‖ < R → HasFDerivAt (w x) (D x z) z)
    (hc : ContinuousOn (uncurry D) (univ ×ˢ Metric.ball 0 R))
    (ha : ∀ x, a x ≠ 0) (hl : ∀ x z, D x 0 z = a x * z)
    (hs : ∀ x z, z ≠ 0 → ‖z‖ < R → w x z ≠ 0) :
    ∃ C : Disc X, C.R = R / 2 ∧ C.first = a ∧
      ∀ x z, ‖z‖ ≤ C.R → C.w x z = w x z ∧ C.D x z = D x z :=
  exists_extension_on w D a (half_pos hR) (half_lt_self hR) hz hd hc ha hl hs

end KT3.Normal.Disc
#print axioms KT3.Normal.Disc.exists_extension_on
#print axioms KT3.Normal.Disc.exists_extension