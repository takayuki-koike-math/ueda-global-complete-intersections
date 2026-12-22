import DPTProduct
import DPTIdeal
import DPTKernelRank

/-! # §2.1. The graded section algebra in the chosen fibre coordinates -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Hilbert.Graded


/-- The image of the section algebra, degree by degree, in fibre coordinates. -/
def system (T : Stage) [T2Space T.X] [CompactSpace T.X] : Series T.X where
  R k := LinearMap.range (encode T k)
  fin k := by
    let _ := finite_global (Line.power T.L k)
    apply Module.Finite.of_surjective (encode T k).rangeRestrict
    rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  mul := by
    rintro m k _ _ ⟨v,rfl⟩ ⟨u,rfl⟩
    exact ⟨gm v u,encode_gm v u⟩

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.system
