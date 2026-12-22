import DPCanonicalCharts
import ANNS.ChapterIII.CurvaturePositive
import ANNS.ChapterIII.LeviComposition

/-! # Positivity of blow-down plus the projective direction metric on affine charts -/

open TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open OneOne Jacobian NormalCoordinates Matrix
open scoped Matrix ComplexOrder ContDiff
namespace Kahler

theorem joint_positive {a b r : ℕ} {A : Mat a} {B : Mat b}
    (ha : A.PosDef) (hb : B.PosDef)
    (P : Matrix (Fin a) (Fin r) ℂ) (Q : Matrix (Fin b) (Fin r) ℂ)
    (inj : ∀ v : H r, P *ᵥ v = 0 → Q *ᵥ v = 0 → v = 0) :
    (pull A P + pull B Q).PosDef := by
  have h₁ : (pull A P).PosSemidef :=
    (ha.posSemidef.transpose.conjTranspose_mul_mul_same P).transpose
  have h₂ : (pull B Q).PosSemidef :=
    (hb.posSemidef.transpose.conjTranspose_mul_mul_same Q).transpose
  rw [← Matrix.transpose_transpose (pull A P + pull B Q)]
  apply Matrix.PosDef.transpose
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(h₁.add h₂).isHermitian.transpose,?_⟩
  intro v hv
  change 0 < h (pull A P + pull B Q) v v
  have e : h (pull A P + pull B Q) v v = h (pull A P) v v + h (pull B Q) v v := by
    rw [h_matrix,h_matrix,h_matrix,add_mulVec,dotProduct_add]
  rw [e,h_pull,h_pull]
  by_cases hP : P *ᵥ v = 0
  · exact add_pos_of_nonneg_of_pos (h_semidef ha.posSemidef _)
      (h_positive hb _ (fun hQ => hv (inj v hP hQ)))
  exact add_pos_of_pos_of_nonneg (h_positive ha _ hP) (h_semidef hb.posSemidef _)

theorem panel_joint (i : Fin (n+1)) (z v : H (n+1))
    (hp : hol (panel i) z *ᵥ v = 0)
    (hq : hol (Slice.first n 1) z *ᵥ v = 0) : v = 0 := by
  rw [hol_mulVec] at hp
  rw [hol_mulVec,(Slice.first n 1).hasFDerivAt.fderiv] at hq
  have e := congrFun hp i
  rw [panel_row] at e
  exact (Slice.blocks n 1).injective (Prod.ext hq (funext fun j =>
    (congrArg (Slice.last n 1 v) (Subsingleton.elim j 0)).trans e))

def directionWeight (z : H (n+1)) : ℝ := FubiniStudy.potential 1 (Slice.first n 1 z)

theorem direction_pull (z : H (n+1)) :
    Levi.hessian (fun v => (directionWeight v : ℂ)) z =
      pull (FubiniStudy.curvature 1 (Slice.first n 1 z)) (hol (Slice.first n 1) z) := by
  have hf := (FubiniStudy.potential_smooth (n:=n) 1).contDiffAt
    ((FubiniStudy.region 1 n).isOpen.mem_nhds (show Slice.first n 1 z ∈
      FubiniStudy.region 1 n from FubiniStudy.radial_pos _))
  exact Levi.formula_127 (g:=fun y => (FubiniStudy.potential 1 y : ℂ))
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hf.of_le (by simp)))
    ((Slice.first n 1).analyticAt z)

theorem panel_positive (i : Fin (n+1)) (z : H (n+1)) {A : Mat (n+1)} (ha : A.PosDef) :
    (pull A (hol (panel i) z) +
      Levi.hessian (fun v => (directionWeight v : ℂ)) z).PosDef := by
  rw [direction_pull]
  exact joint_positive ha (FubiniStudy.fs_posDef _) _ _ (panel_joint i z)

theorem raw_positive {X : Type} [TopologicalSpace X] [T1Space X] {A : Atlas X}
    {p : X} (c : Center A p n) (i : Fin (n+1)) {z : H (n+1)}
    (hz : z ∈ (raw c i).target) {B : Mat (n+1)} (hb : B.PosDef) :
    (pull B (hol (c.e ∘ c.proj ∘ (raw c i).symm) z) +
      Levi.hessian (fun v => (directionWeight v : ℂ)) z).PosDef := by
  have he : c.e ∘ c.proj ∘ (raw c i).symm =ᶠ[𝓝 z] panel i :=
    ((raw c i).open_target.eventually_mem hz).mono fun _ h => raw_projection c i h
  have hu : hol (c.e ∘ c.proj ∘ (raw c i).symm) z = hol (panel i) z := by
    unfold hol
    rw [he.fderiv_eq]
  rw [hu]
  exact panel_positive i z hb

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.joint_positive
#print axioms KT3.CI.DP.Blow.Kahler.panel_joint
#print axioms KT3.CI.DP.Blow.Kahler.direction_pull
#print axioms KT3.CI.DP.Blow.Kahler.panel_positive
#print axioms KT3.CI.DP.Blow.Kahler.raw_positive
