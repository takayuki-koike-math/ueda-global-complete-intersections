import PrincipalCorrectionGlue
import FixedLaurentBundle

/-! # §4.1. Applying Proposition 4.1 to the principal parts and the solution

The positive slots of a are the prescribed coefficients of the poles.
The coefficient of order zero is supplied by the correction theorem.
-/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Principal
noncomputable section
open KT3.SerreRestriction.StepTwo KT3.FlatPicard
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} {P : ProductCover i U n} {N : Edges U Torus}

open KT3.Leading KT3.FlatExtension
variable {ν : ℕ} {a : ℕ → J → Y → ℂ} {f : J → Y → ℂ}
    {cov : iSup U = ⊤} {E : HolBundle.Object A 1}

/-- These are the actual principal parts in the ambient product charts. -/
def parts (P : ProductCover i U n) (ν : ℕ) (a : ℕ → J → Y → ℂ) (j : J) (x : X) : ℂ :=
  KT3.PrincipalPart.part ν (fun l => a (l+1) j (P.projectBase j x)) (P.w j x)

def slots (a : ℕ → J → Y → ℂ) (f : J → Y → ℂ) : ℕ → J → Y → ℂ
  | 0 => f
  | l+1 => a (l+1)

theorem slots_hol (ha : ∀ l, 0 < l → l ≤ ν → Hol A U (a l)) (hf : Hol A U f) :
    ∀ l ≤ ν, Hol A U (slots a f l) := by
  rintro (_|l) hl
  · exact hf
  · exact ha _ (Nat.succ_pos _) hl

theorem slots_value (j : J) (x : X) :
    value ν (slots a f) j (P.projectBase j x) (P.w j x) =
      corrected P (parts P ν a) f j x := by
  rw [value_eq_part_add]
  rfl

variable (D : P.UnitLift cov E)

def edge := FlatTrace.restrict i.val.base P.trace (inflate P.W D.basis.edge)

theorem closed : Cech.Closed (edge D) :=
  FlatTrace.closed i.val.base P.trace _ (closed_inflate P.W _ D.basis.closed)

theorem character : sheafI A.object (Cech.classOf cov (edge D) (closed D)) = Line.cl E :=
  FlatPicard.trace_character (Atlas.regular_of_morphism i) P.trace cov D.lift D.basis

theorem tau (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
    ∀ᶠ x in 𝓝 (show X from i.val.base p), D.tau j k x = transition (edge D) j k p := by
  have hx : i.val.base p ∈ P.W j ⊓ P.W k := ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩
  filter_upwards [(P.W j ⊓ P.W k).isOpen.eventually_mem hx,
    FlatTrace.germ i.val.base P.trace (inflate P.W D.basis.edge) j k p hj hk] with x h hx'
  exact (D.tau_eq j k x h).trans hx'

variable (h : Extends P (edge D) (parts P ν a)) {C ρ M : ℝ}

theorem estimate (hh : P.BundleBound cov C ρ) (hC : 0 < C)
    (hl : HasFlatStructure E) (hne : ¬ Isomorphic E (Line.trivial A))
    (hν : 0 < ν) (ha : ∀ l, 0 < l → l ≤ ν → Hol A U (a l)) (hf : Corrects h f)
    (hM : 0 ≤ M) (hc : CircleBound U ν a ρ M) :
    ∀ j p, p ∈ U j → ‖f j p‖ ≤ C * M := by
  apply D.fixed_bound hh hC hl hne (edge D) (tau D) hν (slots a f) (slots_hol ha hf.1) _ hM
  · exact hc
  · intro j k p hj hk
    simp only [slots_value]
    exact overlap h f hf j k p hj hk

variable [CompactSpace Y] [ConnectedSpace Y]

/-- The class is in H¹(Y,E) for the given line E, using the same unitary
transition functions as in the estimate. -/
theorem solve_estimate (hh : P.BundleBound cov C ρ) (hC : 0 < C)
    (hl : HasFlatStructure E) (hne : ¬ Isomorphic E (Line.trivial A))
    (hν : 0 < ν) (ha : ∀ l, 0 < l → l ≤ ν → Hol A U (a l))
    (hz : obstruction h (closed D) _ cov (FlatPicard.presents E cov (closed D) (character D)) = 0) :
    ∃ f, Corrects h f ∧
      (∀ g, Corrects h g → ∀ j p, p ∈ U j → g j p = f j p) ∧
      ∀ M : ℝ, 0 ≤ M → CircleBound U ν a ρ M → ∀ j p, p ∈ U j → ‖f j p‖ ≤ C * M := by
  have hn : Line.cl E ≠ 0 :=
    fun hz => hne ((Line.eq_iff _ _).mp (hz.trans (Line.zero A).symm))
  obtain ⟨f,hf,hu⟩ := solve h (closed D) cov E (character D) hn hz
  exact ⟨f,hf,hu,fun _ => estimate D h hh hC hl hne hν ha hf⟩

end
end KT3.CI.Principal
#print axioms KT3.CI.Principal.slots_hol
#print axioms KT3.CI.Principal.slots_value
#print axioms KT3.CI.Principal.closed
#print axioms KT3.CI.Principal.character
#print axioms KT3.CI.Principal.tau
#print axioms KT3.CI.Principal.estimate
#print axioms KT3.CI.Principal.solve_estimate
