import JetVanishBlocks
import JetVanishExtend
import JetVanishLine

/-! # Selection for vector-valued homogeneous correction equations

All normal coordinates have the same scalar transition. We take the
inhomogeneous polynomial in each degree as given by lower coefficients.
Finite solvability on the larger charts is an input, with no consistency
assumption between solutions of different orders.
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

namespace KT3.JetEquations
noncomputable section

open FlatPicard
variable {Y : TopCat.{0}} {J : Type} {U : J → Opens Y} {ι : Type} [Fintype ι]
    [Nonempty ι] {A : Atlas Y} {N : Edges U Torus} {R : Source U (Entries ι)}

def PolynomialEquation (A : Atlas Y) (N : Edges U Torus) (R : Source U (Entries ι))
    (F : Family U (Entries ι)) (d : ℕ) : Prop :=
  (∀ a, Hol A U (fun j p => value F d j p a)) ∧
  ∀ j k p, p ∈ U j → p ∈ U k → ∀ l z,
    transition N j k p * homogeneous (value F d k p) l ((transition N j k p)⁻¹ • z)
      - homogeneous (value F d j p) l z = homogeneous (R F d j k p) l z

theorem polynomial_iff {F : Family U (Entries ι)} {d : ℕ} :
    PolynomialEquation A N R F d ↔ Equation A N R F d := by
  constructor
  · rintro ⟨ha,he⟩
    exact ⟨ha,fun j k p hj hk =>
      (difference_iff (transition_ne N j k p) _ _ _).mpr (he j k p hj hk)⟩
  · intro h
    exact ⟨h.hol,fun j k p hj hk =>
      (difference_iff (transition_ne N j k p) _ _ _).mp (h.diff j k p hj hk)⟩

variable [CompactSpace Y] [ConnectedSpace Y]

theorem vector_selection (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N)
    (L : HolBundle.Object A 1) (hz : sheafI A.object (Cech.classOf cov N cl) = Line.cl L)
    (hnt : Nontorsion L) (tri : Triangular R)
    (finite : ∀ b : ℕ, ∃ (V : J → Opens Y) (M : Edges V Torus)
      (S : Source V (Entries ι)) (F : Family V (Entries ι)),
      Larger N R M S ∧ ∀ e, e ≤ b → PolynomialEquation A M S F e) :
    (∃! G : Family U (Entries ι), ∀ d, PolynomialEquation A N R G d) ∧
      ∀ G : Family U (Entries ι), (∀ d, PolynomialEquation A N R G d) → ∀ d, Extends A G d := by
  simp only [polynomial_iff] at finite ⊢
  exact select_extended cov N cl (negative_of_nontorsion L cov N cl hz hnt) tri finite

end
end KT3.JetEquations
#print axioms KT3.JetEquations.polynomial_iff
#print axioms KT3.JetEquations.vector_selection
