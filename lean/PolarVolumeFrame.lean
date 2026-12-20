import OrientedCartesianData
import FaceSignedBasis

/-! # A density-normalized horizontal basis for the polar Jacobian -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily
variable (by' : A.Pure (q+1))
open ANNS.BoxFormStokes

namespace NormalCover
variable {hi gx by'} (F : NormalCover hi gx by')


open KT3.SerreTube.Face ANNS.ChapterIII

variable (gy : Fundamental.Metric by') (a : Fin F.count)

theorem angles_basis_zero (d : ℕ) :
    Polar.angles d (Pi.basisFun ℝ _ 0) = ((0,1) : H d × ℝ) := by
  have h : Fin.tail (Pi.basisFun ℝ (Fin (2*d+1)) 0) = 0 := by
    funext m
    simp [Fin.tail,Pi.basisFun_apply]
  change (Polar.baseLinear d (Fin.tail (Pi.basisFun ℝ _ 0)),Pi.basisFun ℝ _ 0 0) = _
  rw [h,map_zero]
  simp

theorem angles_basis_succ (d : ℕ) (l : Fin (2*d)) :
    Polar.angles d (Pi.basisFun ℝ _ l.succ) =
      (Polar.baseLinear d (Pi.basisFun ℝ _ l),0) := by
  have h : Fin.tail (Pi.basisFun ℝ (Fin (2*d+1)) l.succ) = Pi.basisFun ℝ _ l := by
    funext m
    simp [Fin.tail,Pi.basisFun_apply,Pi.single_apply]
  change (Polar.baseLinear d (Fin.tail (Pi.basisFun ℝ _ l.succ)),Pi.basisFun ℝ _ l.succ 0) = _
  rw [h]
  simp

/-- Keep the angular axis unscaled and normalize the first horizontal axis. -/
def basis (y : Y) (l : Fin (2*(q+1))) : H (q+1) :=
  let c := by'.coord (F.point a)
  (if l.val = 0 then (HodgeVolume.factor gy c (c y))⁻¹ else 1) •
    Polar.baseLinear (q+1) (Pi.basisFun ℝ _ l)

theorem basis_continuousOn :
    ContinuousOn (F.basis gy a) (by'.coord (F.point a)).source := by
  let c := by'.coord (F.point a)
  have hc := by'.admitted (F.point a)
  have hf : ContinuousOn (fun y => HodgeVolume.factor gy c (c y)) c.source :=
    (HodgeVolume.factor_smooth gy hc).continuousOn.comp c.continuousOn
      (fun _ hy => c.map_source hy)
  have hn : ∀ y ∈ c.source, HodgeVolume.factor gy c (c y) ≠ 0 :=
    fun _ hy => (HodgeVolume.factor_pos gy hc (c.map_source hy)).ne'
  apply continuousOn_pi.mpr
  intro l
  by_cases hl : l.val = 0
  · simp only [basis,ite_eq_left hl]
    exact (hf.inv₀ hn).smul continuousOn_const
  · simp only [basis,ite_eq_right hl]
    exact continuousOn_const

theorem basis_det (y : Y) :
    let c := by'.coord (F.point a)
    ∃ L : Model (2*(q+1)) →ₗ[ℝ] Model (2*(q+1)),
      L.det = (HodgeVolume.factor gy c (c y))⁻¹ ∧
      ∀ k, Polar.angles (q+1) (L (Pi.basisFun ℝ _ k)) =
        Matrix.vecCons ((0,1) : H (q+1) × ℝ) (fun l => (F.basis gy a y l,0)) k := by
  intro c
  let h := HodgeVolume.factor gy c (c y)
  refine ⟨moving (2*(q+1)) .inside h,?_,?_⟩
  · rw [det_moving,Side.out,one_div]
  · intro k
    cases k using Fin.cases with
    | zero =>
      rw [moving_angle h (by omega),angles_basis_zero,Matrix.cons_val_zero]
    | succ l =>
      rw [moving_base,map_smul,angles_basis_succ,Matrix.cons_val_succ]
      exact Prod.ext rfl (smul_zero _)

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.angles_basis_zero
#print axioms KT3.SerreRestriction.NormalCover.angles_basis_succ
#print axioms KT3.SerreRestriction.NormalCover.basis_continuousOn
#print axioms KT3.SerreRestriction.NormalCover.basis_det
