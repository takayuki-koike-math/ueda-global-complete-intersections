import JetVanish

/-! # A formal solution from independent finite solutions

For a scalar transition on every normal coordinate the component indexed
by an output coordinate and a monomial of degree d+2 has character
t^(-(d+1)). No identification of consecutive finite solutions is assumed.
The equations may use any data in lower degrees. Coefficients are only
defined on their own open sets, so uniqueness is literal equality.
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

open FlatPicard SerreRestriction.StepTwo.ProductCover

variable {Y : TopCat.{0}} {J : Type} {U : J → Opens Y} {I : ℕ → Type}

/-- Slot d corresponds to a homogeneous term of degree d+2. -/
abbrev Family (U : J → Opens Y) (I : ℕ → Type) :=
  ∀ d, (Σ j, ↥(U j)) → I d → ℂ

abbrev Source (U : J → Opens Y) (I : ℕ → Type) :=
  Family U I → ∀ d, J → J → Y → I d → ℂ

/-- On each overlap the right side depends only on strictly lower slots. -/
def Triangular (R : Source U I) : Prop :=
  ∀ (d : ℕ) (F G : Family U I), (∀ e, e < d → F e = G e) →
    ∀ j k p, p ∈ U j → p ∈ U k → R F d j k p = R G d j k p

def value (F : Family U I) (d : ℕ) (j : J) (p : Y) : I d → ℂ :=
  if h : p ∈ U j then F d ⟨j,p,h⟩ else 0

structure Equation (A : Atlas Y) (N : Edges U Torus) (R : Source U I)
    (F : Family U I) (d : ℕ) : Prop where
  hol : ∀ a, Hol A U (fun j p => value F d j p a)
  diff : ∀ j k p, p ∈ U j → p ∈ U k → ∀ a,
    (transition N j k p)⁻¹ ^ (d+1) * value F d k p a - value F d j p a = R F d j k p a

variable {A : Atlas Y} {N : Edges U Torus} {R : Source U I}

theorem Equation.transfer {F G : Family U I} {d : ℕ} (hf : Equation A N R F d)
    (tri : Triangular R) (eq : ∀ e, e ≤ d → F e = G e) :
    Equation A N R G d := by
  have val : value F d = value G d := by unfold value; rw [eq d le_rfl]
  constructor
  · intro a
    rw [← val]
    exact hf.hol a
  · intro j k p hj hk a
    rw [← val,hf.diff j k p hj hk,tri d F G (fun e h => eq e h.le) j k p hj hk]

variable [CompactSpace Y] [ConnectedSpace Y]
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N)
    (hne : ∀ m, 0 < m → Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0)
    (tri : Triangular R)

include cov cl hne tri in
theorem agree {F G : Family U I} {b : ℕ}
    (hf : ∀ e, e ≤ b → Equation A N R F e) (hg : ∀ e, e ≤ b → Equation A N R G e) :
    ∀ d, d ≤ b → F d = G d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have eq := tri d F G (fun e h => ih e h (h.le.trans hd))
    have same := jet_cech_unique cov N cl (hne (d+1) (Nat.succ_pos d))
      (value F d) (value G d) (hf d hd).hol (hg d hd).hol (by
        intro j k p hj hk a
        rw [(hf d hd).diff j k p hj hk,(hg d hd).diff j k p hj hk,eq j k p hj hk])
    funext s
    rcases s with ⟨j,p,hp⟩
    simpa only [value,dite_eq_left hp] using same j p hp

/- Even if the finite families are chosen separately, the coefficient
of any given degree is the same in every sufficiently long family. -/
include cov cl hne tri in
theorem select (finite : ∀ b : ℕ, ∃ F : Family U I, ∀ e, e ≤ b → Equation A N R F e) :
    ∃! F : Family U I, ∀ d, Equation A N R F d := by
  choose H hH using finite
  let F : Family U I := fun d => H d d
  have hf (d : ℕ) : Equation A N R F d := by
    apply (hH d d le_rfl).transfer tri
    intro e he
    exact agree cov N cl hne tri (fun t ht => hH d t (ht.trans he)) (hH e) e le_rfl
  refine ⟨F,hf,?_⟩
  intro G hG
  funext d
  exact agree cov N cl hne tri (b := d) (fun e _ => hG e) (fun e _ => hf e) d le_rfl

end
end KT3.JetEquations
#print axioms KT3.JetEquations.Equation.transfer
#print axioms KT3.JetEquations.agree
#print axioms KT3.JetEquations.select
