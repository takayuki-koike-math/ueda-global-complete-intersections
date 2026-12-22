import CLPTSmall
import FlatPower
import ResiduePatch

/-! # Small inverse powers obtained from a holomorphic flat extension -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
open IdealSequence HolBundle AnalyticGeometry.Potentials.FlatLines

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {AX : Atlas X} {A : Atlas Y} {n : ℕ} {bx : AX.Pure n}
    (gx : Fundamental.Metric bx) (hk : gx.Kahler)

variable {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (L : HolBundle.Object A 1) {z : Cech.Class Y Torus} (hz : sheafI A.object z = Line.cl L)

omit [MeasurableSpace X] [BorelSpace X] in
include hz in
theorem extension_character (k : ℕ) (F : HolBundle.Object AX 1) (hf : HasFlatStructure F)
    (iso : Isomorphic (F.data.pullObject (ResidueStalks.immersion hi).regular) (Line.power L k)) :
    ∃ u : Cech.Class X Torus, sheafI AX.object u = Line.cl F ∧ pullUnit i u = k • z := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  let : SecondCountableTopology Y := he.toIsEmbedding.secondCountableTopology
  obtain ⟨u,hu⟩ := FlatPicard.character AX F hf
  refine ⟨u,hu,FlatPicard.injective A ?_⟩
  exact ((FlatPicard.pull_class (ResidueStalks.immersion hi).regular F hu).symm.trans
    ((Line.eq_iff _ _).mpr iso)).trans (FlatPicard.power_class L z hz k)

include hz in
theorem small_extension (k : ℕ) (h : 0 < k) (F : HolBundle.Object AX 1) (hf : HasFlatStructure F)
    (iso : Isomorphic (F.data.pullObject (ResidueStalks.immersion hi).regular) (Line.power L k))
    {S : Set (KahlerOne.Space gx)} (hS : S ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a ∈ S, pullUnit i (gauge gx hk a) = -(m • z) := by
  obtain ⟨u,_,hu⟩ := extension_character hi L hz k F hf iso
  obtain ⟨m,hm,a,ha,_,he⟩ := small_restrict_neg gx hk i u hu hS
  exact ⟨m*k,Nat.mul_pos hm h,a,ha,he⟩

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
include hz in
theorem realize_inverse (m : ℕ) {u : Cech.Class X Torus} (hu : pullUnit i u = -(m • z)) :
    Isomorphic ((FlatPicard.realize AX u).data.pullObject (ResidueStalks.immersion hi).regular)
      (Line.dual (Line.power L m)) := by
  apply (Line.eq_iff _ _).mp
  rw [FlatPicard.pull_class _ _ (FlatPicard.realize_class AX u).symm,
    Line.dual_class,FlatPicard.power_class L z hz]
  change sheafI A.object (pullUnit i u) = _
  rw [hu,map_neg]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.extension_character
#print axioms KT3.CI.CLPT.small_extension
#print axioms KT3.CI.CLPT.realize_inverse
