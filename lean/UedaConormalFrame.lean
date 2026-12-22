import IntrinsicNormalParallel
import NormalNegative
import CLPTBundle
import DPFlagPower

/-! # §2.4. The conormal tensor frames in the hypersurface formula

Start with the intrinsic tangent quotient. In the holomorphic normal frame
the coordinate of a projected tangent vector is the differential of the
local defining equation. Dualizing the tensor power of this frame realizes
the coefficient line on the same open cover.
-/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.ComplexTangent AnalyticGeometry.Adjunction
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Ueda
noncomputable section
open KT3.LaurentFamily KT3.SerreRestriction.StepTwo
open CLPT CLPT.BundleFrame

private def toFrame {Y : TopCat.{0}} {A : Atlas Y} (L : HolBundle.Object A 1)
    {V : Opens Y} (e : L.data.Frame V) : Frame L.sheaf V :=
  (RankDescent.Triv.reindex e.basisChart.chart (Equiv.refl (Fin 1))).lineFrame

private theorem toFrame_value {Y : TopCat.{0}} {A : Atlas Y} (L : HolBundle.Object A 1)
    {V : Opens Y} (e : L.data.Frame V) (y : V) :
    atPoint L (toFrame L e) y.property = e.basis y 0 := by
  have he : val (toFrame L e) le_rfl (e.basisChart.basis le_rfl 0) = 1 := by
    change e.basisChart.readMap le_rfl (e.basisChart.basis le_rfl 0) 0 = 1
    simp [e.basisChart.read_basis]
  have ht := span L (toFrame L e) le_rfl (e.basisChart.basis le_rfl 0) y
  rw [he,map_one,one_smul,e.basis_apply] at ht
  exact ht.symm

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {J : Type} {U : J → Opens Y} {q : ℕ}
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    (P : ProductCover i U (q+1))

local notation "L" => normalLine hi bx by'

def normalFrame (j : J) : Frame (L).sheaf (U j) := by
  let := bx.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
  exact toFrame L (IntrinsicNormal.holFrame hi bx by' P j)

/-- The coordinate functional of the normal frame is precisely dw on the quotient. -/
theorem dw_project (j : J) (y : Y) (hj : y ∈ U j)
    (t : X) (ht : i.val.base y ∈ (bx.coord t).source)
    (v : (TA bx).V (i.val.base y)) :
    IntrinsicNormal.project i bx by' y v =
      grad bx t (P.w j) (i.val.base y) ((TA bx).data.read t (i.val.base y) v) •
        atPoint L (normalFrame hi bx by' P j) hj := by
  let := bx.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
  let e := IntrinsicNormal.holFrame hi bx by' P j
  have hm : atPoint L (normalFrame hi bx by' P j) hj =
      (IntrinsicNormal.unitCoord hi bx by' y P j hj).symm 1 :=
    (toFrame_value L e ⟨y,hj⟩).trans (IntrinsicNormal.normalBasis_eq hi bx by' P j ⟨y,hj⟩ 0)
  rw [hm]
  apply (IntrinsicNormal.unitCoord hi bx by' y P j hj).injective
  rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  exact IntrinsicNormal.read_project hi bx by' (P.frame j) y ((P.trace j y).mpr hj) t ht v

/-- The frame (dw_j)^μ of the dual of the μth power of the actual normal bundle. -/
def conormalFrame (μ : ℕ) (j : J) :
    Frame (Line.dual (Line.power L μ)).sheaf (U j) :=
  move (Presentation.Dual.iso (Line.power L μ).data)
    (dualFrame (DP.powerFrame (normalFrame hi bx by' P j) μ))

variable {N : Edges U Torus} (hn : P.Normalized N)

include hn in
theorem normal_ratio (j k : J) (y : Y) (hj : y ∈ U j) (hk : y ∈ U k) :
    ratio (normalFrame hi bx by' P j) (normalFrame hi bx by' P k) y =
      transition N j k y := by
  let := bx.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
  let b := normalFrame hi bx by' P
  let z : ↥(U j ⊓ U k) := ⟨y,hj,hk⟩
  have he := span L (b j) inf_le_left (vec (b k) inf_le_right 1) z
  rw [on_subopen] at he
  have ht : atPoint L (b k) hk = ratio (b j) (b k) y • atPoint L (b j) hj := by
    rw [ratio_val _ _ z]
    exact he
  have hf : atPoint L (b k) hk = transition N j k y • atPoint L (b j) hj := by
    rw [show atPoint L (b k) hk = _ from
      toFrame_value L (IntrinsicNormal.holFrame hi bx by' P k) ⟨y,hk⟩,
      show atPoint L (b j) hj = _ from
      toFrame_value L (IntrinsicNormal.holFrame hi bx by' P j) ⟨y,hj⟩]
    exact IntrinsicNormal.frame_change hi bx by' P hn j k y hj hk
  exact smul_left_injective ℂ (atPoint_ne L (b j) hj) (ht.symm.trans hf)

include hn in
theorem conormal_ratio (μ : ℕ) (j k : J) (y : Y) (hj : y ∈ U j) (hk : y ∈ U k) :
    ratio (conormalFrame hi bx by' P μ j) (conormalFrame hi bx by' P μ k) y =
      (transition N j k y)⁻¹ ^ μ := by
  let b := fun j => DP.powerFrame (normalFrame hi bx by' P j) μ
  let z : ↥(U j ⊓ U k) := ⟨y,hj,hk⟩
  have he : ratio (conormalFrame hi bx by' P μ j) (conormalFrame hi bx by' P μ k) y =
      ratio (b k) (b j) y := by
    unfold conormalFrame
    rw [ratio_val _ _ z,move_coeff,dualFrame_coeff]
    exact (ratio_on (b k) (b j) inf_le_right inf_le_left z).symm
  rw [he,ratio_reverse (b j) (b k) hj hk,DP.power_ratio _ _ hj hk μ,
    normal_ratio hi bx by' P hn j k y hj hk,inv_pow]

theorem conormal_presents (cov : iSup U = ⊤) (hn : P.Normalized N) (μ : ℕ) :
    UedaEstimate.Bundle.Presents (R := A.object) (conormalFrame hi bx by' P μ) cov
      (FlatPicard.negative N μ) := by
  apply LinePull.presents_of_coeff
  intro t p
  rw [FlatPicard.negative_transition]
  exact (ratio_on (T := meet U t)
    (conormalFrame hi bx by' P μ (t 0)) (conormalFrame hi bx by' P μ (t 1))
    (fun _ h => h 0) (fun _ h => h 1) p).symm.trans
    (conormal_ratio hi bx by' P hn μ _ _ p.val (p.property 0) (p.property 1))

end
end KT3.CI.Ueda

#print axioms KT3.CI.Ueda.dw_project
#print axioms KT3.CI.Ueda.normal_ratio
#print axioms KT3.CI.Ueda.conormal_ratio
#print axioms KT3.CI.Ueda.conormal_presents
