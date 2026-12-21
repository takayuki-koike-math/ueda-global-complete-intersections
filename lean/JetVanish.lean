import ANNS.ChapterIII.FiberCoefficientUnique
import NormalNegativeEdge

/-! # Uniqueness of the coefficient equations for scalar transition functions

The same unitary transition acts on each component. The component type
may record both a vector component and a monomial of fixed total degree.
The hypotheses compare coboundaries on the given open sets only.
-/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle FiberExpansion
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

open KT3.FlatPicard

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section

variable {Y : TopCat.{0}} [CompactSpace Y] [ConnectedSpace Y]
    {A : Atlas Y} {J : Type} {U : J → Opens Y}
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N)
    {m : ℕ}

theorem jet_vanish
    (hne : Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0)
    (a : J → Y → ℂ) (ha : Hol A U a)
    (ht : ∀ j k p, p ∈ U j → p ∈ U k → transition N j k p ^ m * a j p = a k p) :
    ∀ j p, p ∈ U j → a j p = 0 := by
  apply FiberExpansion.vanish cov (negative_closed cl m) hne ha
  intro j k p hj hk
  rw [negative_transition,inv_pow,← ht j k p hj hk,
    inv_mul_cancel_left₀ (pow_ne_zero m (transition_ne N j k p))]

theorem jet_cech_unique {I : Type}
    (hne : Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0)
    (F G : J → Y → I → ℂ)
    (hF : ∀ a, Hol A U (fun j p => F j p a))
    (hG : ∀ a, Hol A U (fun j p => G j p a))
    (hδ : ∀ j k p, p ∈ U j → p ∈ U k → ∀ a,
      (transition N j k p)⁻¹ ^ m * F k p a - F j p a =
      (transition N j k p)⁻¹ ^ m * G k p a - G j p a) :
    ∀ j p, p ∈ U j → F j p = G j p := by
  intro j p hj
  funext a
  refine primitive_unique cov (negative_closed cl m) hne (hF a) (hG a) ?_ j p hj
  intro i k y hi hk
  rw [negative_transition]
  exact hδ i k y hi hk a

/-- One family of equations for each degree, with the inhomogeneous term
determined by the smaller positive slots. Slot m stands for degree m+1. -/
theorem jet_induction_unique {I : ℕ → Type}
    (hne : ∀ m : ℕ, 0 < m → Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0)
    (F G : ∀ m, J → Y → I m → ℂ)
    (hF : ∀ m, 0 < m → ∀ a, Hol A U (fun j p => F m j p a))
    (hG : ∀ m, 0 < m → ∀ a, Hol A U (fun j p => G m j p a))
    (hδ : ∀ m, 0 < m →
      (∀ l, 0 < l → l < m → ∀ j p, p ∈ U j → F l j p = G l j p) →
      ∀ j k p, p ∈ U j → p ∈ U k → ∀ a,
        (transition N j k p)⁻¹ ^ m * F m k p a - F m j p a =
        (transition N j k p)⁻¹ ^ m * G m k p a - G m j p a) :
    ∀ m, 0 < m → ∀ j p, p ∈ U j → F m j p = G m j p := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    exact jet_cech_unique cov N cl (hne m hm) _ _ (hF m hm) (hG m hm)
      (hδ m hm (fun l hl hlm => ih l hlm hl))

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_vanish
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_cech_unique
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_induction_unique
