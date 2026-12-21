import TwistedNative
import TwistedWedge

/-! # Identifying the three L² pairings with the native integral pairings -/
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

/-- The convention for the inner product of the complex is conjugate
linear in the first argument. ANNS `l2` has the opposite order. -/
def integralPair (k : ℕ) (u v : (dualPresentation B).Form ⊤ n k) : ℂ :=
  l2 g h ((dualPresentation B).asMixed ⊤ n k v)
    ((dualPresentation B).asMixed ⊤ n k u)

structure DolbeaultRead.MetricRead (R : DolbeaultRead K B n q) : Prop where
  prev : ∀ u v, K.prev.pair u v = integralPair g h q (R.prev u) (R.prev v)
  mid : ∀ u v, K.mid.pair u v = integralPair g h (q+1) (R.mid u) (R.mid v)
  next : ∀ u v, K.next.pair u v = integralPair g h (q+1+1) (R.next u) (R.next v)

namespace NativeDolbeault

theorem stage_pair (u v : D.Global n q) :
    (stage g h D q).pair u v = integralPair g h q (D.readForm n q u) (D.readForm n q v) :=
  embed_inner g h (globalTest D n q u) (globalTest D n q v)

theorem metricRead : (read g h D q e).MetricRead g h q :=
  ⟨stage_pair g h D q,middle_pair g h D q e,stage_pair g h D (q+1+1)⟩

end NativeDolbeault
end
end KT3
#print axioms KT3.NativeDolbeault.stage_pair
#print axioms KT3.NativeDolbeault.metricRead
