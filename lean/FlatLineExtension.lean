import FlatPower
import FlatTrivializations
import FlatExtensionClass

/-! # Extension of holomorphic unitary flat lines along a continuous retraction -/
open CategoryTheory TopologicalSpace Opposite
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle AnalyticGeometry
open Potentials.FlatLines OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.FlatPicard
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}

open ANNS.ChapterII.FaceNeighborhood.StrongRetraction
variable {f : Y → X} (hf : A.Regular AX f) (L : HolBundle.Object A 1)

structure Extension (hf : A.Regular AX f) (L : HolBundle.Object A 1) where
  line : HolBundle.Object AX 1
  flat : HasFlatStructure line
  identifies : Isomorphic (line.data.pullObject hf) L

/-- The retraction need only be continuous. Its pullback acts on locally
constant coefficients. The resulting bundle is holomorphic. -/
theorem extend (hl : HasFlatStructure L) (r : X ⟶ Y) (hid : Adjunction.base hf ≫ r = 𝟙 Y) :
    Nonempty (Extension hf L) := by
  obtain ⟨u,hu⟩ := character A L hl
  let z := pullConstant r Torus 1 u
  refine ⟨⟨realize AX z,realize_flat AX z,(Line.eq_iff _ _).mp ?_⟩⟩
  rw [pull_class hf _ (realize_class AX z).symm]
  unfold z
  rw [← pull_comp,hid,pull_id,hu]

variable {J : Type} {U : J → Opens X} (cov : iSup U = ⊤)

/-- A choice of parallel unit frames with its actual transition cocycle. -/
structure Parallel (F : HolBundle.Object AX 1) (cov : iSup U = ⊤) where
  edge : Edges U Torus
  frame : ∀ j, Descent.Frame F.sheaf (U j)
  represents : UedaEstimate.Bundle.Presents (R := AX.object) frame cov edge

variable {F : HolBundle.Object AX 1} {cov} (B : Parallel F cov)

theorem Parallel.closed : Cech.Closed B.edge := B.represents.closed

theorem Parallel.picard : sheafI AX.object (Cech.classOf cov B.edge B.closed) = Line.cl F :=
  UedaEstimate.Bundle.presentation_picard (R := AX.object) B.frame cov B.represents F.rank

theorem Parallel.transition (j k : J) (x : ↥(U j ⊓ U k)) :
    AX.object.value x (Descent.Frame.coeff (B.frame j) (B.frame k) inf_le_left inf_le_right) =
      Cech.transition B.edge j k x.val :=
  UedaEstimate.Bundle.presentation_value (R := AX.object) _ cov B.represents j k x

open Descent.Frame
def Parallel.coefficient (j : J) : F.data.HolSections (U j) ≃ AX.Ring (U j) :=
  (F.data.fromSheaf (U j)).symm.toEquiv.trans
    ⟨val (B.frame j) le_rfl,vec (B.frame j) le_rfl,
      fun u => vec_val (B.frame j) le_rfl u,fun u => val_vec (B.frame j) le_rfl u⟩

open OrderedCech.TopologicalComparison
theorem parallel (F : HolBundle.Object AX 1) (hF : HasFlatStructure F)
    (cov : iSup U = ⊤) (ht : DegreeOne.Trivializing U) : Nonempty (Parallel F cov) := by
  obtain ⟨z,hz⟩ := character AX F hF
  obtain ⟨a,ha,rfl⟩ := FlatExtension.represents cov ht z
  exact ⟨⟨a,frames F cov ha hz,presents F cov ha hz⟩⟩

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.extend
#print axioms KT3.FlatPicard.Parallel.picard
#print axioms KT3.FlatPicard.Parallel.transition
#print axioms KT3.FlatPicard.Parallel.coefficient
#print axioms KT3.FlatPicard.parallel
