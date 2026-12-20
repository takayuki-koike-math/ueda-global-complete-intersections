import UniformEstimate

/-! # The uniform Laurent estimate from a direct realization of the tube data

The hypothesis concerns the same normalized sequence and deformed cycles as
the coordinate formulation, so that either construction can use the same
choice of representative and orthogonal limit.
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

namespace LaurentFamily
variable {Y : TopCat.{0}} [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : ComplexGeometry.Atlas Y}
  (F : LaurentFamily A U Q)
  {G : Type} [AddCommGroup G]
  {B P R Z K T : Type} [AddCommGroup B] [Module ℂ B]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup T] [Module ℂ T]

/-- Direct tube data along every chosen sequence of deformed cycles. -/
def DataRealization (gauge : H → Cech.Class Y Torus)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (D : EllipticFamily V E W) (represent : Z → E) : Prop :=
  ∀ (s : ∀ n, F.Example n) (b : J → ℕ → ℂ),
    (∀ j, LocalRate s j (b j)) →
    ∀ (k : ℕ) (η : ℕ → H), Tendsto η atTop (𝓝 0) →
    (∀ n, gauge (η n) = Cech.classOf F.cover (F.edge (s (n+k)).q) (F.closed _)) →
    ∀ (L : OrthogonalLimit V η) (ξ : Z) (u : ℕ → E),
    Tendsto u atTop (𝓝 (represent ξ)) →
    (∀ᶠ n in atTop, (D.C (L.parameter n)).d (u n) = 0) →
    Nonempty (TubeData (H →L[ℝ] ℂ) (H →L[ℝ] ℂ) L
      (S.serreY (S.residue ξ) (r.hodgeY L.v)))

theorem uniform_of_tube_data (conn : ∀ j, IsConnected (U j : Set Y))
    (form : Cech.Class Y ℝ →ₗ[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ x, gauge (form x) = onClass Y turn x)
    (restrict : G →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (r : HodgeRestriction B H P R V) (S : ResidueDuality P R Z K T r.classes)
    (gaugeX : B → G) (comm : ∀ ω, restrict (gaugeX ω) = gauge (r.forms ω))
    (D : EllipticFamily V E W) (hw : Subsingleton W)
    (represent : Z → E) (hrep : ∀ ξ, (D.C 0).d (represent ξ) = 0)
    (data : F.DataRealization gauge r S D represent) : F.Uniform := by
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
  obtain ⟨u,hu,closed⟩ := D.sequence hw L (represent ξ) (hrep ξ)
  exact data s b hb k η ht hg L ξ u hu closed

end LaurentFamily
end
end KT3

#print axioms KT3.LaurentFamily.DataRealization
#print axioms KT3.LaurentFamily.uniform_of_tube_data
