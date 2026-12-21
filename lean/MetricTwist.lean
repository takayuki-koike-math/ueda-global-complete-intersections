import NativePairings
import StarWedgeTwist

/-! # The zero-order adjoints on a Dolbeault complex with the geometric pairings -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge FormTopology
open scoped InnerProductSpace

namespace KT3
noncomputable section
open CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8300
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {A : Atlas X} {n r : ℕ}
    {b : A.Pure n} {B : HolBundle.Object A r} (g : Fundamental.Metric b)
    (h : (dualPresentation B).Metric) (D : Cover (dualPresentation B))
    (q : ℕ) {F : Type} [AddCommGroup F] [Module ℂ F]
    (e : F ≃ₗ[ℂ] D.Global n (q+1))


variable {E Z : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup Z] [Module ℂ Z]
    {K : DolbeaultComplex E F Z}


variable {V : Type} [AddCommGroup V] [Module ℂ V] (T : AntiParameter B V)
    (R : DolbeaultRead K B n q) (M : R.MetricRead g h q)

namespace AntiParameter

omit [T2Space X] in
include M in
theorem adjoint_prev (hq : q+1 ≤ n) (a : V) (y : F) :
    ∃ x, ∀ u, K.mid.pair (T.prevAction R a u) y = K.prev.pair u x := by
  obtain ⟨z,hz⟩ := T.exists_adjoint g h q a (R.mid y) hq
  refine ⟨R.prev.symm z,fun u => ?_⟩
  rw [M.mid,M.prev,T.read_prev,R.prev.apply_symm_apply]
  exact hz (R.prev u)

omit [T2Space X] in
include M in
theorem adjoint_mid (hq : q+1+1 ≤ n) (a : V) (y : Z) :
    ∃ x, ∀ u, K.next.pair (T.midAction R a u) y = K.mid.pair u x := by
  obtain ⟨z,hz⟩ := T.exists_adjoint g h (q+1) a (R.next y) hq
  refine ⟨R.mid.symm z,fun u => ?_⟩
  rw [M.next,M.mid,T.read_mid,R.mid.apply_symm_apply]
  exact hz (R.mid u)

def metricTwist (M : R.MetricRead g h q) (hq : q+1+1 ≤ n) : FlatTwist K V :=
  T.twist R (T.adjoint_prev g h q R M (le_trans (Nat.le_succ _) hq))
    (T.adjoint_mid g h q R M hq)

end AntiParameter
end
end KT3
#print axioms KT3.AntiParameter.adjoint_prev
#print axioms KT3.AntiParameter.adjoint_mid
#print axioms KT3.AntiParameter.metricTwist
