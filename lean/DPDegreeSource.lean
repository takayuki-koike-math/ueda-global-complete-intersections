import DPFlagStep
import ANNS.ChapterIII.CurveAlongIntegral
import ANNS.ChapterIII.DivisorGeometricProduct
import ANNS.ChapterIII.IntersectionIdealPower
import ANNS.ChapterIII.StrictPrime
import ANNS.ChapterIII.EmptyModification
import ANNS.ChapterIII.IrreducibleClosedSpace
import ANNS.ChapterIII.PureByBranches

/-! # §5. The geometric source for integration over a smooth cut -/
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

omit [T2Space S.X] [SecondCountableTopology S.X] [T2Space T.X] [SecondCountableTopology T.X] in
theorem image_smooth : IsComplexManifold (subspace T.A.object (Set.range C.i.val.base)) := by
  let := C.t2
  let := C.countable
  let J := defining C.i
  have ht : Topology.IsEmbedding (show J.base → T.X from J.inclusionMap.val.base) :=
    J.inclusion_closed.toIsEmbedding
  refine ⟨ht.t2Space,ht.secondCountableTopology,?_⟩
  intro z
  let y := (imageIso C.closed).inv.val.base z
  have hy : (imageIso C.closed).hom.val.base y = z :=
    congrArg (fun f : J.object ⟶ J.object => f.val.base z) (imageIso C.closed).inv_hom_id
  exact ⟨n,(S.A.pure_iff.mpr C.small y).ofIsoAt (imageIso C.closed) hy⟩

def source : Source T.A.object (Set.range C.i.val.base) where
  domain := S.A.object
  map := (imageIso C.closed).hom
  smooth := S.A.manifold
  modification := by
    rw [smooth_singular (image_smooth C)]
    exact iso_over (example_2_31_i S.A.manifold) (example_2_31_i (image_smooth C))
      (Components.manifold_reduced S.A.manifold) (Components.manifold_reduced (image_smooth C))
      (imageIso C.closed)

omit [T2Space T.X] [SecondCountableTopology T.X] in
theorem source_map : (source C).arrow = C.i := imageIso_comp C.closed

variable [ConnectedSpace S.X]

def prime : Weil.Component T.A.object :=
  ⟨Set.range C.i.val.base,(Weil.on_manifold T.A.manifold).mpr
    ⟨image_hypersurface C.closed (fun y => (C.large _).trans (congrArg Nat.succ (C.small y).symm)),
      Components.range_irreducible C.i (by
        rw [Dimension.irreducible_iff_connected (example_2_31_i S.A.manifold),
          manifold_regular S.A.manifold]
        exact isConnected_univ (α := S.X))⟩⟩

def divisor := single (prime C)

theorem support : Weil.support (divisor C) = Set.range C.i.val.base := Modification.single_support _

theorem compact [CompactSpace S.X] : IsCompact (Weil.support (divisor C)) := by
  rw [support]
  exact isCompact_range (f := (show S.X → T.X from C.i.val.base)) C.i.val.base.hom.continuous

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.image_smooth
#print axioms KT3.CI.DP.Degree.source
#print axioms KT3.CI.DP.Degree.prime
#print axioms KT3.CI.DP.Degree.support
#print axioms KT3.CI.DP.Degree.compact
