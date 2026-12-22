import ClosedImageComparison
import ANNS.ChapterII.SplittingSheaf
import ANNS.ChapterIII.LineBundleOperations

/-! # §5. The flag of strict transforms and its cohomology sequence

Index the curve by 0, so the k-th stage here is X_{k+1} in the paper.
The sheaf maps and the closed embeddings are part of the geometric flag.
No exactness or vanishing assumption on the induced cohomology maps is needed.
-/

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

namespace KT3.CI.DP
noncomputable section

structure Stage where
  X : TopCat.{0}
  A : Atlas X
  L : HolBundle.Object A 1

namespace Stage

abbrev M (S : Stage) (a : ℕ) : Serre.Coefficients S.A := (Line.power S.L a).sheaf
abbrev H1 (S : Stage) (a : ℕ) := Serre.Group S.A (S.M a) 1
abbrev Global (S : Stage) (a : ℕ) := sec (S.M a) ⊤

end Stage

/-- The exact sequences of §5 for positive powers. -/
structure Step (S T : Stage) where
  i : S.A.object ⟶ T.A.object
  closed : ClosedEmbedding.Presentation i
  mult : ∀ a : ℕ, T.M a ⟶ T.M (a+1)
  restrict : ∀ a : ℕ, T.M (a+1) ⟶ ImageComparison.direct i (S.M (a+1))
  zero : ∀ a, mult a ≫ restrict a = 0
  seq : ∀ a, (ShortComplex.mk (mult a) (restrict a) (zero a)).ShortExact

namespace Step

variable {S T : Stage} (f : Step S T)

/-- The restriction on global sections, with the direct-image target
    read as a section over the smaller manifold. -/
def trace (a : ℕ) (s : T.Global (a+1)) : S.Global (a+1) :=
  (f.restrict a).val.app (op ⊤) s

theorem lift (a : ℕ) (hz : Subsingleton (T.H1 a)) :
    Function.Surjective (f.trace a) :=
  Splitting.epi_of_H1_zero (f.seq a) (ModuleCat.isZero_iff_subsingleton.mpr hz)

include f in
theorem vanish (a : ℕ) (hT : Subsingleton (T.H1 a)) (hS : Subsingleton (S.H1 (a+1))) :
    Subsingleton (T.H1 (a+1)) := by
  let N := ImageComparison.direct f.i (S.M (a+1))
  have hN : Subsingleton (Underlying.H N 1) := by
    constructor
    intro u v
    apply (Underlying.compare N 1).symm.injective
    apply (ImageComparison.equivalence f.closed (S.M (a+1)) 1).injective
    exact hS.elim _ _
  have hM : Subsingleton (Underlying.H (T.M a) 1) := by
    constructor
    intro u v
    apply (Underlying.compare (T.M a) 1).symm.injective
    exact hT.elim _ _
  apply subsingleton_of_forall_eq 0
  intro z
  apply (Underlying.compare (T.M (a+1)) 1).injective
  rw [map_zero]
  obtain ⟨u,hu⟩ := Sheaf.H.longSequence_exact₂ (Underlying.forgetExact (f.seq a))
    (Underlying.compare (T.M (a+1)) 1 z) (hN.elim _ _)
  rw [← hu,hM.elim u 0,map_zero]

end Step

/-- A flag of n successive divisors, with levels 0 through n. -/
structure Flag (n : ℕ) where
  level : ℕ → Stage
  step : ∀ k, k < n → Step (level k) (level (k+1))

namespace Flag

variable {n ℓ : ℕ} (F : Flag n)

/-- The degree-zero case on the blow-ups and the curve cases are the
    only boundary conditions for the double induction. -/
structure Boundary (ℓ : ℕ) : Prop where
  blowup : ∀ k, k < n → Subsingleton ((F.level (k+1)).H1 0)
  curve : ∀ a, 0 < a → a < ℓ → Subsingleton ((F.level 0).H1 a)

/-- Induct first on the exponent and then up the flag starting at the curve. -/
theorem vanish (b : F.Boundary ℓ) {a : ℕ} (ha : a < ℓ) :
    ∀ k, k < n → Subsingleton ((F.level (k+1)).H1 a) := by
  induction a with
  | zero => exact b.blowup
  | succ a ih =>
    intro k hk
    have hprev := ih (Nat.lt_of_succ_lt ha)
    induction k with
    | zero => exact (F.step 0 hk).vanish a (hprev 0 hk) (b.curve _ (Nat.succ_pos a) ha)
    | succ k ihk =>
      exact (F.step (k+1) hk).vanish a (hprev _ hk) (ihk (Nat.lt_of_succ_lt hk))

theorem surjective {a : ℕ} (b : F.Boundary (a+1)) (k : ℕ) (hk : k < n) :
    Function.Surjective ((F.step k hk).trace a) :=
  (F.step k hk).lift a (F.vanish b (Nat.lt_succ_self a) k hk)

end Flag
end
end KT3.CI.DP

#print axioms KT3.CI.DP.Step.lift
#print axioms KT3.CI.DP.Step.vanish
#print axioms KT3.CI.DP.Flag.vanish
#print axioms KT3.CI.DP.Flag.surjective
