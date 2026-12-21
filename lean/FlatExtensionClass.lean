import FlatTrace
import ANNS.ChapterII.GoodDegreeComparison
import ANNS.ChapterII.CechBaseSingular
import ANNS.ChapterII.FaceNeighborhoodCohomology

/-! # Restriction of edge classes and lifting them along a retraction -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open OrderedCech.Comparison OrderedCech.TopologicalComparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open scoped Topology Classical

namespace KT3.FlatExtension
noncomputable section
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} {J G : Type} [AddCommGroup G]
    {U : J → Opens Y} {W : J → Opens X} (f : Y ⟶ X)
    (h : ∀ j p, f p ∈ W j ↔ p ∈ U j) (cov : iSup U = ⊤)

theorem class_restrict (hw : iSup W = ⊤) (a : Edges W G) (ha : Cech.Closed a) :
    Cech.classOf cov (FlatTrace.restrict f h a) (FlatTrace.closed f h a ha) =
      pullConstant f G 1 (Cech.classOf hw a ha) := by
  let q : OrderedCech.Refinement (family f W) U := ⟨id,fun j p hp => (h j p).mpr hp⟩
  rw [Cech.classOf,Cech.classOf,pullConstant,pullSheaf_refine f (constant f G) hw cov q,
    cl_onC,cl_pull]
  rfl

theorem represents (hw : iSup W = ⊤) (ht : DegreeOne.Trivializing W) (x : Cech.Class X G) :
    ∃ (a : Edges W G) (ha : Cech.Closed a), Cech.classOf hw a ha = x := by
  obtain ⟨z,rfl⟩ := (kappa_one_bijective hw ht G).2 x
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  exact ⟨a,ha,rfl⟩

open ANNS.ChapterII.FaceNeighborhood.StrongRetraction

theorem lift (hw : iSup W = ⊤) (ht : DegreeOne.Trivializing W)
    (r : X ⟶ Y) (hid : f ≫ r = 𝟙 Y) (x : Cech.Class Y G) :
    ∃ (a : Edges W G) (ha : Cech.Closed a),
      Cech.classOf hw a ha = pullConstant r G 1 x ∧
      Cech.classOf cov (FlatTrace.restrict f h a) (FlatTrace.closed f h a ha) = x := by
  obtain ⟨a,ha,he⟩ := represents hw ht (pullConstant r G 1 x)
  refine ⟨a,ha,he,?_⟩
  rw [class_restrict f h cov hw a ha,he,← pull_comp,hid,pull_id]

end
end KT3.FlatExtension
#print axioms KT3.FlatExtension.class_restrict
#print axioms KT3.FlatExtension.represents
#print axioms KT3.FlatExtension.lift
