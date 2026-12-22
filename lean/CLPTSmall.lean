import CLPTSmallTurn
import PotentialTurns
import KahlerOne
import CohomologyRestriction

/-! # Arbitrarily small ambient parameters for positive multiples of a flat character -/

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
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 34000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
open IdealSequence HodgeGauge

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {AX : Atlas X} {A : Atlas Y} {n : ℕ} {bx : AX.Pure n}
    (gx : Fundamental.Metric bx) (hk : gx.Kahler)

/-- The sign agrees with the comparison on actual local potentials. -/
def real_form {R H : Type} [AddCommGroup R] [Module ℂ R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : Cech.Class X ℝ ≃ₗ[ℝ] R) (h : H ≃ₗ⋆[ℂ] R) : Cech.Class X ℝ ≃ₗ[ℝ] H where
  toFun x := h.symm (HodgeGauge.factor • signed e x)
  invFun a := (signed e).symm (HodgeGauge.factor⁻¹ • h a)
  left_inv x := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply,inv_smul_smul₀ factor_ne,LinearEquiv.symm_apply_apply]
  right_inv a := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply,smul_inv_smul₀ factor_ne,LinearEquiv.symm_apply_apply]
  map_add' x y := by rw [map_add,smul_add,map_add]
  map_smul' a x := by
    change h.symm (HodgeGauge.factor • signed e (a • x)) =
      a • h.symm (HodgeGauge.factor • signed e x)
    rw [map_smul (signed e),← Complex.coe_smul a (signed e x),smul_comm HodgeGauge.factor (a : ℂ),
      LinearEquiv.map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul]

def coordinates : Cech.Class X ℝ ≃ₗ[ℝ] KahlerOne.Space gx :=
  real_form (X := X) (H := KahlerOne.Space gx) (R := StructureDual.H1 AX) (realEquiv gx hk) (KahlerOne.hodge gx hk)

def gauge (a : KahlerOne.Space gx) : Cech.Class X Torus :=
  onClass X turn ((coordinates gx hk).symm a)

theorem small_multiple (u : Cech.Class X Torus)
    {S : Set (KahlerOne.Space gx)} (hS : S ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a ∈ S, gauge gx hk a = m • u := by
  obtain ⟨m,hm,x,hx,he⟩ := small_turn AX (coordinates gx hk) u 0 hS
  exact ⟨m,hm,_,hx,by rw [gauge,LinearEquiv.symm_apply_apply,he]⟩

variable (i : A.object ⟶ AX.object) (u : Cech.Class X Torus) {k : ℕ} {c : Cech.Class Y Torus}
    (hu : pullUnit i u = k • c) {S : Set (KahlerOne.Space gx)}

include hu in
theorem small_restrict (hS : S ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a ∈ S,
      gauge gx hk a = m • u ∧ pullUnit i (gauge gx hk a) = (m*k) • c := by
  obtain ⟨m,hm,a,ha,he⟩ := small_multiple gx hk u hS
  exact ⟨m,hm,a,ha,he,by rw [he,map_nsmul,hu,mul_smul]⟩

include hu in
theorem small_restrict_neg (hS : S ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a ∈ S,
      gauge gx hk a = -(m • u) ∧ pullUnit i (gauge gx hk a) = -((m*k) • c) := by
  obtain ⟨m,hm,a,ha,he⟩ := small_multiple gx hk (-u) hS
  rw [smul_neg] at he
  exact ⟨m,hm,a,ha,he,by rw [he,map_neg,map_nsmul,hu,mul_smul]⟩

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.real_form
#print axioms KT3.CI.CLPT.coordinates
#print axioms KT3.CI.CLPT.small_multiple
#print axioms KT3.CI.CLPT.small_restrict
#print axioms KT3.CI.CLPT.small_restrict_neg
