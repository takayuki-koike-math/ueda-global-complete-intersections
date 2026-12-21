import NormalPicardDual
import NormalPicardPhases
import ProductCharts
import EmbeddingEstimate
import ANNS.ChapterIII.LineBundleOperations

/-! # The normal class of an embedded hypersurface in adapted coordinates

An ideal generator transforms as a conormal frame. Duality therefore
removes the inverse in the comparison with the given unitary transition. -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open Descent OrderedCech OrderedCech.Comparison
open AnalyticGeometry Potentials.FlatLines HolBundle
open KT3.LaurentFamily KT3.IdealSequence
open scoped Classical
namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y} {n q : ℕ}
    (P : ProductCover i O n) (cov : iSup O = ⊤) (N : Edges O Torus)

include cov in
theorem closed_of_normalized (hn : P.Normalized N) : Cech.Closed N :=
  LinePull.closed_of_inverse i P.frame P.trace cov N hn

def Parallel : Prop :=
  PhaseEdge.Parallel O (fun j k p => P.factor j k (i.val.base p))

theorem parallel_of_normalized (hn : P.Normalized N) : P.Parallel := by
  intro j k
  have he : (fun p : ↥(O j ⊓ O k) => P.factor j k (i.val.base p.val)) =
      fun p => (transition N j k p.val)⁻¹ :=
    funext fun p => hn j k p.val p.property.1 p.property.2
  constructor
  · rw [he]
    exact (Transition.value_local N j k).comp (fun t => (UedaEstimate.point t)⁻¹)
  · intro p
    refine (congrArg (fun z : ℂ => ‖z‖) (hn j k _ p.property.1 p.property.2)).trans ?_
    rw [norm_inv,unitary N j k _ p.property.1 p.property.2,inv_one]

theorem exists_normalized (cov : iSup O = ⊤) (h : P.Parallel) :
    ∃ a : Edges O Torus, Cech.Closed a ∧ P.Normalized a := by
  let f := fun j k (p : Y) => P.factor j k (i.val.base p)
  let a := PhaseEdge.edges O f h
  have ha : P.Normalized (-a) := by
    intro j k p hj hk
    rw [LinePull.transition_neg a hj hk,inv_inv]
    exact (PhaseEdge.read O f h hj hk).symm
  exact ⟨-a,P.closed_of_normalized cov _ ha,ha⟩

theorem normalized_unique {a b : Edges O Torus}
    (ha : P.Normalized a) (hb : P.Normalized b) : a = b := by
  apply PhaseEdge.ext
  intro j k p hj hk
  exact inv_injective ((ha _ _ _ hj hk).symm.trans (hb _ _ _ hj hk))

variable [T2Space X] [SecondCountableTopology X] (P : ProductCover i O (q+1))

theorem normal_picard (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    (cov : iSup O = ⊤) (N : Edges O Torus) (cl : Cech.Closed N) (hn : P.Normalized N) :
    sheafI A.object (Cech.classOf cov N cl) =
      Intersection.restrictLine i (Line.cl (Line.dual (idealLine hi bx by'))) := by
  have he : lineClass (sheaf i) (rank_one hi bx by') = Line.cl (idealLine hi bx by') :=
    (class_eq_iff _ (idealLine hi bx by').rank).mpr ⟨idealLineIso hi bx by'⟩
  rw [Line.dual_class,map_neg,← he]
  exact LinePull.dual_class i P.frame P.trace cov N hn (rank_one hi bx by') cl

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.closed_of_normalized
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.normal_picard
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.parallel_of_normalized
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.exists_normalized
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.normalized_unique
