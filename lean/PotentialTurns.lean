import PhaseAlignment
import ANNS.ChapterII.LocalDRCycle

/-! # Real potentials and the canonical Čech–Dolbeault degree-one sign -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000


namespace KT3.HodgeGauge
noncomputable section
variable {X Y : TopCat.{0}} {P R B H : Type}
  [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Submodule ℂ H}
  (eX : Cech.Class X ℝ ≃ₗ[ℝ] P) (eY : Cech.Class Y ℝ ≃ₗ[ℝ] R)
  (r : HodgeRestriction B H P R V)

/-- ANNS uses its canonical comparison to derived functors. In degree one
the Čech coboundary of local potentials corresponds to minus the class of
their derivative. Keep the geometric Hodge map and negate the coefficient
coordinate on both spaces. -/
def signed (e : Cech.Class Y ℝ ≃ₗ[ℝ] R) : Cech.Class Y ℝ ≃ₗ[ℝ] R :=
  e.trans (LinearEquiv.neg ℝ)

theorem signed_apply (x : Cech.Class Y ℝ) : signed eY x = -eY x := rfl

theorem signed_comm (restrictR : Cech.Class X ℝ → Cech.Class Y ℝ)
    (hn : ∀ x, r.classes (eX x) = eY (restrictR x))
    (restrict : Cech.Class X Torus →+ Cech.Class Y Torus)
    (ht : ∀ x, restrict (onClass X turn x) = onClass Y turn (restrictR x)) (t : B) :
    restrict (gaugeX (signed eX) r t) = gauge (signed eY) r (r.forms t) :=
  comm _ _ r restrictR (by intro x; rw [signed_apply,signed_apply,map_neg,hn]) restrict ht t

theorem signed_of_class (η : H) (x : Cech.Class Y ℝ)
    (h : HodgeGauge.factor • eY x = -r.hodgeY η) :
    gauge (signed eY) r η = onClass Y turn x := by
  unfold gauge
  congr 1
  apply (signed eY).injective
  rw [liftY,LinearEquiv.apply_symm_apply,signed_apply,← neg_eq_iff_eq_neg.mpr h,
    smul_neg,inv_smul_smul₀ factor_ne]

end
end KT3.HodgeGauge

namespace KT3.LaurentFamily
open OrderedCech.TopologicalComparison HodgeGauge
noncomputable section
variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    {s : ∀ n, F.Example n} {m : ℕ}

/-- Differences of local real potentials on the original cover. -/
structure Potential (O : J → Opens Y) where
  p : J → Y → ℝ
  loc : ∀ i j, IsLocallyConstant
    (fun y : ↥((O i : Set Y) ∩ O j) => p j y.val - p i y.val)

namespace Potential

variable (D : Potential O)

def edge : Edges O ℝ := fun t =>
  ⟨fun x => D.p (t 1) x.val - D.p (t 0) x.val,
    (D.loc (t 0) (t 1)).comp_continuous (show Continuous
      (fun x : meet O t => (⟨x.val,x.property 0,x.property 1⟩ :
        ↥((O (t 0) : Set Y) ∩ O (t 1)))) from continuous_subtypeVal.subtype_mk _)⟩

theorem value (j l : J) (x : Y) (hj : x ∈ O j) (hl : x ∈ O l) :
    Transition.value D.edge j l x = D.p l x - D.p j x := by
  have h : x ∈ meet O ![j,l] := by
    intro t
    fin_cases t
    · exact hj
    exact hl
  rw [Transition.value,dite_eq_left h]
  rfl

theorem closed : Cech.Closed D.edge := by
  apply Transition.closed_of_add
  intro i j l x hi hj hl
  rw [D.value _ _ x hi hj,D.value _ _ x hj hl,D.value _ _ x hi hl]
  abel

variable {P R B H : Type}
  [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Submodule ℂ H}
  (eY : Cech.Class Y ℝ ≃ₗ[ℝ] R)
  (r : HodgeRestriction B H P R V)

def turns (η : H)
    (h : HodgeGauge.factor • eY (classOf F.cover D.edge D.closed) = -r.hodgeY η)
    (hg : gauge (signed eY) r η = classOf F.cover (F.edge (s m).q) (F.closed _)) :
    Turns s m :=
  ⟨D.p,D.edge,D.closed,D.value,(signed_of_class eY r η _ h).symm.trans hg⟩

end Potential
end
end KT3.LaurentFamily
#print axioms KT3.HodgeGauge.signed_apply
#print axioms KT3.HodgeGauge.signed_comm
#print axioms KT3.HodgeGauge.signed_of_class
#print axioms KT3.LaurentFamily.Potential.closed
#print axioms KT3.LaurentFamily.Potential.turns
