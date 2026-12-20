import GeneralReduction
import RotatedLaurent
import CompactDiscs
import DeformedSequence
import TubeIntegration

/-!
# Proposition 4.1 from local Laurent data, cohomology and tube coordinates

Uniformity is simultaneous in the input family. In particular the pole cap
and coefficient class need not be related. The remaining geometric comparison
is required on positive radii, before either limiting process.
-/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



namespace KT3
open Laurent Leading
noncomputable section

variable {H E W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [AddCommGroup W] [Module ℂ W]
  {V : Submodule ℂ H} {η : ℕ → H}

def PolarModel.Charts (L : OrthogonalLimit V η) {pair : ℂ} (P : PolarModel pair)
    (u : ℕ → E) (σ : E) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S : FixedTube H (L.b ∘ L.φ),
    Nonempty (CoefficientModel E u σ H S.boundary S.bulk S.value) ∧
    S.value L.v = P.P.radialIntegral P.μ r

/-- From the smooth elliptic complex to a tube comparison, including
Stokes and the normal angular limit. -/
theorem deformed_tube (D : EllipticFamily V E W) (hw : Subsingleton W)
    (L : OrthogonalLimit V η) (σ : E) (hσ : (D.C 0).d σ = 0) {pair : ℂ}
    (charts : ∀ u : ℕ → E, Tendsto u atTop (𝓝 σ) →
      (∀ᶠ n in atTop, (D.C (L.parameter n)).d (u n) = 0) →
      ∃ P : PolarModel pair, P.Charts L u σ) :
    Nonempty (TubeData (H →L[ℝ] ℂ) (H →L[ℝ] ℂ) L pair) := by
  obtain ⟨u,hu,closed⟩ := D.sequence hw L σ hσ
  obtain ⟨P,hP⟩ := charts u hu closed
  apply tube_data L P
  filter_upwards [hP] with r hr
  obtain ⟨S,⟨M⟩,he⟩ := hr
  exact ⟨S,⟨M.toData hu⟩,he⟩

namespace LaurentFamily
variable {Y : TopCat.{0}} [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : ComplexGeometry.Atlas Y}
  (F : LaurentFamily A U Q)
  {G : Type} [AddCommGroup G]
  {B P R Z K T : Type} [AddCommGroup B] [Module ℂ B]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup T] [Module ℂ T]

/-- The charts are for these sections, after scaling, rotation, deleting
a finite prefix and following the direction subsequence. -/
def CoordinateRealization (gauge : H → Cech.Class Y Torus)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (D : EllipticFamily V E W) (represent : Z → E) : Prop :=
  ∀ (s : ∀ n, F.Example n) (b : J → ℕ → ℂ),
    (∀ j, LocalRate s j (b j)) →
    ∀ (k : ℕ) (η : ℕ → H), Tendsto η atTop (𝓝 0) →
    (∀ n, gauge (η n) = Cech.classOf F.cover (F.edge (s (n+k)).q) (F.closed _)) →
    ∀ (L : OrthogonalLimit V η) (ξ : Z) (u : ℕ → E),
    Tendsto u atTop (𝓝 (represent ξ)) →
    (∀ᶠ n in atTop, (D.C (L.parameter n)).d (u n) = 0) →
    ∃ polar : PolarModel (S.serreY (S.residue ξ) (r.hodgeY L.v)),
      polar.Charts L u (represent ξ)

/-- Stokes and the angular integral are derived from geometric forms
and positive-radius coordinate comparisons. -/
theorem uniform_of_charts (conn : ∀ j, IsConnected (U j : Set Y))
    (form : Cech.Class Y ℝ →ₗ[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ x, gauge (form x) = onClass Y turn x)
    (restrict : G →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (gaugeX : B → G) (comm : ∀ ω, restrict (gaugeX ω) = gauge (r.forms ω))
    (D : EllipticFamily V E W) (hw : Subsingleton W)
    (represent : Z → E) (hrep : ∀ ξ, (D.C 0).d (represent ξ) = 0)
    (charts : F.CoordinateRealization gauge r S D represent) : F.Uniform := by
  by_contra hn
  let s := fun n => Classical.choice (F.normalize hn n)
  choose b hb using fun j => rotate s j (conn j)
  obtain ⟨d,e,c,hc⟩ := distance_data A
  let tf := (form.comp e.symm.toLinearMap).toContinuousLinearMap
  have htf (x : Cech.Class Y ℝ) : gauge (tf (e x)) = onClass Y turn x := by
    change gauge (form (e.symm (e x))) = _
    rw [e.symm_apply_apply,hodge]
  have he (v : H) (hv : v ∈ V) : ∃ g, restrict g = gauge v := by
    rw [← r.image] at hv
    obtain ⟨ω,rfl⟩ := hv
    exact ⟨gaugeX ω,comm ω⟩
  refine general_obstruction (B := H →L[ℝ] ℂ) (W := H →L[ℝ] ℂ)
    A F.cover e hc F.normal F.closedN (fun n => F.edge (s n).q)
    (fun _ => F.closed _) (fun _ => F.nontrivial _) (fun n => F.cap (s n).q)
    (fun n => (s n).data) (shrinking 2)
    (fun n => (shrinking_mem (by norm_num : (0:ℝ) < 2) n).1.le)
    (shrinking_zero 2) (fun n => (s n).defect) (fun n => (s n).sharp.ge)
    tf gauge htf restrict he noExt r S ?_
  intro k η ht hg L ξ
  exact deformed_tube D hw L (represent ξ) (hrep ξ) (charts s b hb k η ht hg L ξ)

/-- Use the exact sequence and the Serre pairing of Lemma 4.3 to
discharge vanishing at the untwisted parameter. -/
theorem uniform_of_exact (conn : ∀ j, IsConnected (U j : Set Y))
    (form : Cech.Class Y ℝ →ₗ[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ x, gauge (form x) = onClass Y turn x)
    (restrict : G →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (gaugeX : B → G) (comm : ∀ ω, restrict (gaugeX ω) = gauge (r.forms ω))
    {O I : Type} [AddCommGroup O] [Module ℂ O] [AddCommGroup I] [Module ℂ I]
    (hi : Function.Injective r.forms)
    (δ : O →ₗ[ℂ] I) (j : I →ₗ[ℂ] P) (hz : ∀ y, δ y = 0)
    (h₁ : Function.Exact δ j) (h₂ : Function.Exact j r.classes)
    (serre : W →ₗ[ℂ] Module.Dual ℂ I) (hserre : serre.Nondegenerate)
    (D : EllipticFamily V E W)
    (represent : Z → E) (hrep : ∀ ξ, (D.C 0).d (represent ξ) = 0)
    (charts : F.CoordinateRealization gauge r S D represent) : F.Uniform := by
  have h₀ : Function.Exact (LinearMap.id : O →ₗ[ℂ] O) δ :=
    fun y => ⟨fun _ => ⟨y,rfl⟩,fun _ => hz y⟩
  have hw := (r.vanishing hi _ δ j Function.surjective_id h₀ h₁ h₂ serre hserre).2
  exact F.uniform_of_charts conn form gauge hodge restrict noExt r S gaugeX comm D hw
    represent hrep charts

end LaurentFamily
end
end KT3

#print axioms KT3.deformed_tube
#print axioms KT3.LaurentFamily.uniform_of_charts
#print axioms KT3.LaurentFamily.uniform_of_exact
