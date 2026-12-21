import JetVanishDiagonal

/-! # Restriction from larger base charts

The larger domains may vary with the truncation. The uniqueness theorem
is on the original domains, including for solutions that are not assumed
to extend. No non-torsion or uniqueness hypothesis on the larger cover
is needed.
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
variable {Y : TopCat.{0}} {J : Type} {U V : J → Opens Y} {I : ℕ → Type}

def restrict (h : ∀ j, U j ≤ V j) (F : Family V I) : Family U I :=
  fun d s => F d ⟨s.1,s.2.1,h s.1 s.2.2⟩

theorem restrict_value (h : ∀ j, U j ≤ V j) (F : Family V I) (d : ℕ)
    (j : J) (p : Y) (hp : p ∈ U j) :
    value (restrict h F) d j p = value F d j p := by
  rw [value,value,dite_eq_left hp,dite_eq_left (show p ∈ V j from h j hp)]
  rfl

variable {A : Atlas Y} {N : Edges U Torus} {M : Edges V Torus}
    {R : Source U I} {S : Source V I}

/-- The transitions agree after restriction and so do the known terms
on the right side of the coefficient equations. -/
structure Larger (N : Edges U Torus) (R : Source U I) (M : Edges V Torus)
    (S : Source V I) : Prop where
  contains : ∀ j, closure (U j : Set Y) ⊆ (V j : Set Y)
  phase : ∀ j k p, p ∈ U j → p ∈ U k → transition N j k p = transition M j k p
  known : ∀ F d j k p, p ∈ U j → p ∈ U k →
    R (restrict (fun j _ hp => contains j (subset_closure hp)) F) d j k p = S F d j k p

theorem Larger.sub (L : Larger N R M S) (j : J) : U j ≤ V j :=
  fun _ hp => L.contains j (subset_closure hp)

theorem Larger.pull (L : Larger N R M S) {F : Family V I} {d : ℕ}
    (h : Equation A M S F d) : Equation A N R (restrict L.sub F) d := by
  constructor
  · intro a j p hp
    apply (h.hol a j p (L.sub j hp)).congr
    exact ((U j).isOpen.eventually_mem hp).mono fun y hy =>
      congrFun (restrict_value L.sub F d j y hy).symm a
  · intro j k p hj hk a
    rw [L.phase j k p hj hk,restrict_value L.sub F d k p hk,
      restrict_value L.sub F d j p hj,h.diff j k p (L.sub j hj) (L.sub k hk)]
    exact congrFun (L.known F d j k p hj hk).symm a

def Extends (A : Atlas Y) (G : Family U I) (d : ℕ) : Prop :=
  ∃ (V : J → Opens Y) (f : J → Y → I d → ℂ),
    (∀ j, closure (U j : Set Y) ⊆ (V j : Set Y)) ∧
    (∀ a, Hol A V (fun j p => f j p a)) ∧
    ∀ j p, p ∈ U j → f j p = value G d j p

variable [CompactSpace Y] [ConnectedSpace Y]

theorem select_extended (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N)
    (hne : ∀ m, 0 < m → Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0)
    (tri : Triangular R) (finite : ∀ b : ℕ, ∃ (V : J → Opens Y) (M : Edges V Torus)
      (S : Source V I) (F : Family V I), Larger N R M S ∧ ∀ e, e ≤ b → Equation A M S F e) :
    (∃! G : Family U I, ∀ d, Equation A N R G d) ∧
      ∀ G : Family U I, (∀ d, Equation A N R G d) → ∀ d, Extends A G d := by
  constructor
  · apply select cov N cl hne tri
    intro b
    obtain ⟨V,M,S,F,L,h⟩ := finite b
    exact ⟨restrict L.sub F,fun e he => L.pull (h e he)⟩
  · intro G hg d
    obtain ⟨V,M,S,F,L,h⟩ := finite d
    have eq := agree cov N cl hne tri (b := d) (fun e he => L.pull (h e he))
      (fun e _ => hg e) d le_rfl
    refine ⟨V,value F d,L.contains,(h d le_rfl).hol,?_⟩
    intro j p hp
    rw [← restrict_value L.sub F d j p hp]
    unfold value
    rw [eq]

end
end KT3.JetEquations
#print axioms KT3.JetEquations.restrict_value
#print axioms KT3.JetEquations.Larger.pull
#print axioms KT3.JetEquations.select_extended
