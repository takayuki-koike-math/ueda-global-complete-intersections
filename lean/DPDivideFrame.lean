import DPCanonicalFano
import CLPTBundleFrame
import SlicePullFrame
import VolumeFrame

/-! # Pullback frames divided by the tautological exceptional section -/

open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8400
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
open HolBundle AnalyticGeometry PointBlowup
open KT3.ResidueStalks.VolumeFrame (shrink)
variable {X : TopCat.{0}} {A : Atlas X} {n m : ℕ}

namespace Divide

open AnalyticGeometry.Cartier.Pullback CLPT.BundleFrame

def native (L : HolBundle.Object A 1) (j : L.data.I) : Frame L.sheaf (L.data.U j) :=
  (L.data.frames.e j).lineFrame

theorem native_ratio (L : HolBundle.Object A 1) (j k : L.data.I) {x : X}
    (hj : x ∈ L.data.U j) (hk : x ∈ L.data.U k) :
    ratio (native L j) (native L k) x = Adjunction.factor L j k x := by
  let T := L.data.U j ⊓ L.data.U k
  let y : T := ⟨x,hj,hk⟩
  refine (ratio_val _ _ y).trans ?_
  rw [Atlas.value (A:=A) (W:=T)]
  refine Eq.trans ?_ (Line.cech_transition L j k inf_le_left inf_le_right y)
  exact congrArg (GeometricDescent.atPoint A.functions y) (congrArg (fun z ↦
    (Descent.unitSection A.object.space.toRingedSpace T z).toMul.val)
    (L.data.frames.line.edge_a j k inf_le_left inf_le_right)).symm

variable [T1Space X] {p : X} (c : Center A p n) (F : HolBundle.Object A 1)
    {U V : Opens X} {j k : Radial.Idx n} {x : c.space}

abbrev rawLine := PoleFrame.bundle (FlatIdeal.pull c.morphism F.sheaf)
  (Radial.divisorLine c).sheaf

theorem comparison_exists : Nonempty ((corrected c F).sheaf ≅ rawLine c F) := by
  have h := FramePullback.invertible (ringed c.morphism) F.rank
  have e := (Radial.divisorLine c).rank
  apply (class_eq_iff (corrected c F).rank (Framing.invertible_tensor h (dual_rank e))).mp
  refine (corrected_class c F).trans ?_
  rw [sub_eq_add_neg]
  refine Eq.trans ?_ (Framing.remark_3_104_tensor h (dual_rank e)).symm
  exact congrArg₂ (fun u v : Picard.Classes c.atlas.object => u + v)
    (Intersection.restrict_apply c.morphism F.rank) (dual_class e).symm

def comparison : (corrected c F).sheaf ≅ rawLine c F :=
  Classical.choice (comparison_exists c F)

def domain (U : Opens X) (j : Radial.Idx n) : Opens c.space :=
  FlatIdeal.pre c.morphism U ⊓ Radial.U c j

def basis (a : Frame F.sheaf U) (j : Radial.Idx n) :
    Frame (corrected c F).sheaf (domain c U j) :=
  move (comparison c F) (PoleFrame.simple (Radial.divisorLine c).rank.finite
    (shrink (FlatIdeal.along c.morphism a) inf_le_left)
    (shrink (native (Radial.divisorLine c) j) inf_le_right))

theorem basis_ratio (a : Frame F.sheaf U) (b : Frame F.sheaf V)
    (ha : c.proj x ∈ U) (hb : c.proj x ∈ V)
    (hj : x ∈ Radial.U c j) (hk : x ∈ Radial.U c k) :
    ratio (basis c F a j) (basis c F b k) x =
      ratio a b (c.proj x) * Adjunction.factor (Radial.divisorLine c) k j x := by
  let T := domain c U j ⊓ domain c V k
  let z : T := ⟨x,⟨ha,hj⟩,hb,hk⟩
  refine (ratio_val _ _ z).trans ?_
  unfold basis
  rw [move_coeff,PoleFrame.coeff_simple,map_mul]
  have e := ratio_on (FlatIdeal.along c.morphism a) (FlatIdeal.along c.morphism b)
    (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) z
  have f := ratio_on (native (Radial.divisorLine c) k) (native (Radial.divisorLine c) j)
    (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right) z
  exact congrArg₂ (· * ·) (e.symm.trans (ratio_along c.morphism a b ha hb))
    (f.symm.trans (native_ratio _ _ _ hk hj))

theorem equation_ratio (hj : x ∈ Radial.U c j) (hk : x ∈ Radial.U c k) :
    Radial.equation c k x =
      Adjunction.factor (Radial.divisorLine c) k j x * Radial.equation c j x := by
  rw [← Radial.component_eq c k hk,← Radial.component_eq c j hj]
  exact Adjunction.component_change _ _ hk hj

end Divide
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Divide.native_ratio
#print axioms KT3.CI.DP.Blow.Divide.comparison_exists
#print axioms KT3.CI.DP.Blow.Divide.basis_ratio
#print axioms KT3.CI.DP.Blow.Divide.equation_ratio
