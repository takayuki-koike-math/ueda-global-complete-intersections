import SerreIntegral

/-! # The order of the factors in the integral on the hypersurface -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Partners
open ANNS.NonnegativeCohomology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 230000

namespace KT3
noncomputable section
namespace StructureDual

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {q : ℕ} {b : A.Pure (q+1)} (g : Fundamental.Metric b)
    (u : Anti A) (θ : CanonicalDual.Cocycles (line A) (q+1) q)

/-- The test form goes first. The evaluation pairing for dual coefficients
in ANNS puts the canonical form first. Both total degrees are odd. -/
def testFirst : ℂ :=
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  (evaluation (line A).data).flip.integrate g u.val θ.val

omit [T2Space X] in
theorem testFirst_eq : testFirst g u θ = -Serre.integral (E := line A) g u.val θ.val := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have h := (evaluation (line A).data).integrate_flip g θ.val u.val
  rw [show (q+1+q)*(0+1) = 2*q+1 by omega, pow_succ, pow_mul, neg_sq,
    one_pow, one_pow, one_mul, neg_one_mul] at h
  exact h

theorem testFirst_pairing :
    testFirst g u θ = -pairing g (Nat.add_comm 1 q)
      (CanonicalDual.project (iso A) b q θ) (antiClass b u) := by
  rw [testFirst_eq, integral_pairing]

end StructureDual

variable {X Y Z K T : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup K] [Module ℂ K] [AddCommGroup T] [Module ℂ T]
    {r : X →ₗ[ℂ] Y}

private theorem neg_perfect {B : K →ₗ[ℂ] Module.Dual ℂ Y} (h : B.Nondegenerate) :
    (-B).Nondegenerate := by
  constructor
  · intro z hz
    apply h.1 z
    intro y
    exact neg_eq_zero.mp (hz y)
  · intro y hy
    apply h.2 y
    intro z
    exact neg_eq_zero.mp (hy z)

/-- Reversing both odd pairs preserves the same connecting map and
the actual residue, including its sign. -/
def ResidueDuality.testFirst (D : ResidueDuality X Y Z K T r) :
    ResidueDuality X Y Z K T r where
  residue := D.residue
  boundary := D.boundary
  exactness := D.exactness
  serreX := -D.serreX
  serreY := -D.serreY
  nondegX := neg_perfect D.nondegX
  nondegY := neg_perfect D.nondegY
  naturality := fun y x => congrArg Neg.neg (D.naturality y x)

end
end KT3
#print axioms KT3.StructureDual.testFirst_eq
#print axioms KT3.StructureDual.testFirst_pairing
#print axioms KT3.ResidueDuality.testFirst
