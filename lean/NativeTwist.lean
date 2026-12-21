import MetricTwist

/-! # The twisted complex over the ANNS spaces of smooth forms -/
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



namespace NativeDolbeault
variable {V : Type} [AddCommGroup V] [Module ℂ V] (T : AntiParameter B V)

def flat (hq : q+1+1 ≤ n) :
    FlatTwist (complex g h D q e) V :=
  T.metricTwist g h q (read g h D q e) (metricRead g h D q e) hq

theorem flat_map (hq : q+1+1 ≤ n) (a : V) (u : D.Global n q) :
    D.readForm n (q+1) (e (((flat g h D q e T hq).twisted a).d u)) =
      (dualPresentation B).dbar ⊤ n q (D.readForm n q u) -
        T.wedge n q a (D.readForm n q u) := by
  let R := read g h D q e
  change R.mid ((complex g h D q e).d u - T.prevAction R a u) = _
  rw [map_sub,R.read_d,T.read_prev]
  rfl

end NativeDolbeault
end
end KT3
#print axioms KT3.NativeDolbeault.flat
#print axioms KT3.NativeDolbeault.flat_map
