import DPDegreeClass
import ANNS.ChapterIII.DivisorIntegralLocal

/-! # §5. The integral over a prime represented by the given smooth source -/
open CategoryTheory Set Function Filter TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open AnalyticGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Degree
noncomputable section

open KT3.IdealSequence Integration Principal Components Resolution
variable {S T : Stage} {n : ℕ} (C : Cut S T n)
    [T2Space S.X] [SecondCountableTopology S.X]
    [T2Space T.X] [SecondCountableTopology T.X]

open Presentation MeasureTheory CurveMass ChernProduct DivisorMetric
open Integration.Source Integration.DivisorCurrent
variable [ConnectedSpace S.X] [CompactSpace S.X] [CompactSpace T.X]

abbrev windows := centers T.A.manifold (chartDim C.large)

theorem on_source (f : Fin n → Factor T.A) :
    divisorNumber (divisor C) C.large (compact C) f =
      (source C).value T.A.manifold (chartDim C.large) (chartDim C.small) (windows C)
        (ambientForm C.large (windows C) (productCycle (List.ofFn f) List.length_ofFn).val)
        ⟨univ,isCompact_univ (X := S.X)⟩ := by
  let a := chartDim C.large
  let B := windows C
  let K := exhaustion T.A.manifold a
  let b := chartDim C.small
  let w := ambientForm C.large B (productCycle (List.ofFn f) List.length_ofFn).val
  have ha : AnalyticSubset T.A.object (Set.range C.i.val.base) := (prime C).property.1
  have ht : IsDivisorIntegral T.A.manifold a B K (divisor C)
      ((source C).current T.A.manifold a b B K) :=
    (single_iff (prime C)).mpr
      (isIntegral T.A.manifold a B K (source C) b ha (Nat.le_succ n))
  obtain ⟨χ⟩ := exists_cutoff T.A.manifold a (compact C)
  have hc : IsCompact (Set.range C.i.val.base) := (support C) ▸ compact C
  have hk := Intersection.compact_trace T.A.manifold a B hc w
  have he := (source C).along_eq_current T.A.manifold a b B K w hk ha
    (Intersection.Cut T.A.manifold a B K χ w) (fun _ hx =>
      (Intersection.cut_near _ _ _ _ χ w ((support C).ge hx)).self_of_nhds.symm)
  refine (formula_204_geometric (divisor C) C.large B K ht (compact C) f
    (Nat.succ_pos _) χ).symm.trans (he.symm.trans ?_)
  exact (source C).value_independent T.A.manifold a b B w _ _
    ((source C).trace_supported T.A.manifold a b B w hk ha) (fun _ _ _ h => (h trivial).elim)

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.on_source
