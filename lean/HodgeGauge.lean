import ANNS.ChapterIII.PicardRealEquivalence
import ResiduePairing

/-!
# Real parameters for the flat unitary classes in Proposition 4.1

ANNS III.2.138 supplies the real-linear equivalence induced by the inclusion
of real constants in the structure sheaf. Hodge conjugation is the one
specified by `HodgeRestriction`. The convention for turning logarithms into
Dolbeault classes is kept explicit.
-/

open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard (O reals periodGroup)
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 22000

namespace KT3.HodgeGauge
noncomputable section

/-- With parallel frames `exp (-ℓⱼ)` and `dℓⱼ = bar η - η`, write
`ℓⱼ = factor * bⱼ` for real potentials. The ordered transition then has
lift `bₖ - bⱼ` in turns, as checked below. We use the Dolbeault convention
sending this coboundary of smooth potentials to the class of `∂̄bⱼ`.
Consequently the conjugate Hodge class is `factor` times the class of
the lift. This is a choice of the comparison convention, not a construction
of the smooth frames or the Dolbeault representatives. -/
def factor : ℂ := -(2 * Real.pi * Complex.I)

theorem factor_ne : factor ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

theorem parallel_frame_turn (bj bk : ℝ) {ℓj ℓk : ℂ}
    (hj : ℓj = factor * bj) (hk : ℓk = factor * bk) :
    UedaEstimate.point (turn (bk - bj)) * Complex.exp (-ℓj) = Complex.exp (-ℓk) := by
  rw [point_turn, Kazama.phase, ← Complex.exp_add, hj, hk, factor, Complex.ofReal_sub]
  congr 1
  ring

variable {X Y : TopCat.{0}} {P R B H : Type}
  [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Submodule ℂ H}
  (eX : Cech.Class X ℝ ≃ₗ[ℝ] P) (eY : Cech.Class Y ℝ ≃ₗ[ℝ] R)
  (r : HodgeRestriction B H P R V)

/-- A turn-valued real cohomology parameter gives a holomorphic one-form
by inverse Hodge conjugation. The scalar is applied before conjugation. -/
def form : Cech.Class Y ℝ →ₗ[ℝ] H where
  toFun x := r.hodgeY.symm (factor • eY x)
  map_add' x y := by rw [map_add, smul_add, map_add]
  map_smul' a x := by
    change r.hodgeY.symm (factor • eY (a • x)) = a • r.hodgeY.symm (factor • eY x)
    rw [map_smul eY, ← Complex.coe_smul a (eY x), smul_comm factor (a : ℂ),
      r.hodgeY.symm.map_smulₛₗ,
      Complex.conj_ofReal, Complex.coe_smul]

/-- Turn coordinates of a holomorphic one-form on Y. -/
def liftY (η : H) : Cech.Class Y ℝ :=
  eY.symm (factor⁻¹ • r.hodgeY η)

/-- Turn coordinates of a holomorphic one-form on X. -/
def liftX (ω : B) : Cech.Class X ℝ :=
  eX.symm (factor⁻¹ • r.hodgeX ω)

def gauge (η : H) : Cech.Class Y Torus := onClass Y turn (liftY eY r η)

def gaugeX (ω : B) : Cech.Class X Torus := onClass X turn (liftX eX r ω)

theorem form_hodge (x : Cech.Class Y ℝ) :
    r.hodgeY (form eY r x) = factor • eY x := by
  change r.hodgeY (r.hodgeY.symm _) = _
  rw [LinearEquiv.apply_symm_apply]

theorem liftY_form (x : Cech.Class Y ℝ) : liftY eY r (form eY r x) = x := by
  rw [liftY, form_hodge, inv_smul_smul₀ factor_ne,
    LinearEquiv.symm_apply_apply]

theorem form_liftY (η : H) : form eY r (liftY eY r η) = η := by
  apply r.hodgeY.injective
  rw [form_hodge, liftY, LinearEquiv.apply_symm_apply,
    smul_inv_smul₀ factor_ne]

theorem hodge (x : Cech.Class Y ℝ) :
    gauge eY r (form eY r x) = onClass Y turn x := by
  rw [gauge, liftY_form]

variable (restrictR : Cech.Class X ℝ → Cech.Class Y ℝ)
  (naturality : ∀ x, r.classes (eX x) =
    eY (restrictR x))
  (restrict : Cech.Class X Torus →+ Cech.Class Y Torus)
  (turn_naturality : ∀ x, restrict (onClass X turn x) = onClass Y turn (restrictR x))

include naturality in
theorem lift_restrict (ω : B) :
    restrictR (liftX eX r ω) = liftY eY r (r.forms ω) := by
  apply eY.injective
  rw [← naturality, liftX,
    LinearEquiv.apply_symm_apply, map_smul, r.naturality, liftY, LinearEquiv.apply_symm_apply]

include naturality turn_naturality in
theorem comm (ω : B) :
    restrict (gaugeX eX r ω) = gauge eY r (r.forms ω) := by
  rw [gaugeX, turn_naturality, lift_restrict eX eY r restrictR naturality, gauge]

/-- The real-linear coordinate isomorphism used as `eX` and `eY` above,
with its map on underlying cohomology classes. -/
theorem real_coordinates {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [SecondCountableTopology Z] {n : ℕ} {A : Atlas Z}
    {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler) :
    ∃ e : Cech.Class (TopCat.of Z) ℝ ≃ₗ[ℝ] Hs (O A.object) 1,
      ∀ x, e x = Sheaf.H.map (reals A.object) 1 x :=
  ⟨realEquiv g hg, realEquiv_apply g hg⟩

end
end KT3.HodgeGauge

#print axioms KT3.HodgeGauge.factor_ne
#print axioms KT3.HodgeGauge.parallel_frame_turn
#print axioms KT3.HodgeGauge.form
#print axioms KT3.HodgeGauge.gauge
#print axioms KT3.HodgeGauge.gaugeX
#print axioms KT3.HodgeGauge.form_hodge
#print axioms KT3.HodgeGauge.liftY_form
#print axioms KT3.HodgeGauge.form_liftY
#print axioms KT3.HodgeGauge.hodge
#print axioms KT3.HodgeGauge.lift_restrict
#print axioms KT3.HodgeGauge.comm
#print axioms KT3.HodgeGauge.real_coordinates