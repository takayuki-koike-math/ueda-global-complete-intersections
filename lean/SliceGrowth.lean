import SliceRadialGrowth
import ANNS.ChapterIII.FiberLaurentCalculus
import CompactDiscs

/-! # From scalar holomorphic germs to the uniform directional estimate

In each fixed direction the sums need only agree as germs, point by point.
ANNS Laurent recovery on a small circle identifies their coefficients on
a common circle obtained from compactness of the base.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

open Metric ANNS.ChapterIII.FiberExpansion.Laurent ANNS.AnnularCauchy

theorem recover_germ {f : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hs : ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun d => a d * t^(d+2)) (f t)) (d : ℕ) :
    a d = coefficient (R/2) f (↑(d+2 : ℕ)) := by
  let e : ℕ → ℤ := fun n => ↑(n+2 : ℕ)
  have he : Function.Injective e := by
    intro n m h
    dsimp [e] at h
    omega
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    hs
  let r := min ρ (R/2)
  have hr : 0 < r := lt_min hρ (half_pos hR)
  have hr' : r ≤ R / 2 := min_le_right _ _
  have hsmall : SeriesOn r f (Function.extend e a 0) := by
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) ρ :=
      mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).le.trans (min_le_left _ _))
    apply (he.hasSum_iff ?_).mp
    · apply (hb hz').congr_fun
      intro k
      rw [Function.comp_apply,he.extend_apply]
      exact congrArg (a k * ·) (zpow_natCast z (k+2))
    · intro k hk
      rw [Function.extend_apply' (f := e) a (0 : ℤ → ℂ) k hk]
      exact zero_mul _
  have han : DifferentiableOn ℂ f (annulus (r/2) R) :=
    ha.differentiableOn.mono fun _ hz => mem_closedBall_zero_iff.mpr hz.2.le
  have hlarge : SeriesOn r f (coefficient (R/2) f) :=
    common (half_pos hr) han ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  exact (he.extend_apply a 0 d).symm.trans (congrFun (hsmall.unique hlarge hr) (e d))

section Compact
variable {Y : Type} [TopologicalSpace Y] {K : Set Y}
    {g : Y × ℂ → ℂ} {a : Y → ℕ → ℂ}

def GermSums (K : Set Y) (g : Y × ℂ → ℂ) (a : Y → ℕ → ℂ) : Prop :=
  (∀ y ∈ K, ∀ᶠ z in 𝓝 (y, (0 : ℂ)),
    ContinuousAt g z ∧ AnalyticAt ℂ (fun t => g (z.1,t)) z.2) ∧
  (∀ y ∈ K, ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun d => a y d * t^(d+2)) (g (y,t)))

theorem growth_of_germs (hk : IsCompact K) (hg : GermSums K g a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ y ∈ K, ∀ d, ‖a y d‖ ≤ M^(d+1) := by
  have ht := Leading.compact_tube hk
    (fun y z => ContinuousAt g (y,z) ∧ AnalyticAt ℂ (fun t => g (y,t)) z) hg.1
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  have hc : ContinuousOn g (K ×ˢ closedBall (0:ℂ) R) :=
    fun z hz => (hb hz.2 _ hz.1).1.continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  let r := R / 2
  have hr : 0 < r := half_pos hR
  obtain ⟨M,hM,hm⟩ := radial_base (a := fun y : K => a y.val)
    (A := max 0 C * r⁻¹) (D := r⁻¹) (by positivity) (by positivity)
    (fun y d => by
      have he := recover_germ (f := fun t => g (y.val,t)) hR
        (fun t ht => (hb ht _ y.property).2) (hg.2 _ y.property) d
      rw [he]
      have hbound (t : ℂ) (ht : t ∈ Loop r) : ‖g (y.val,t)‖ ≤ max 0 C := by
        have ht' : t ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr
          ((mem_sphere_zero_iff_norm.mp ht).le.trans (half_le_self hR.le))
        exact (hC _ ⟨y.property,ht'⟩).trans (le_max_right _ _)
      refine (coefficient_bound hr _ hbound).trans_eq ?_
      rw [zpow_neg,zpow_natCast,← inv_pow,pow_succ r⁻¹ (d+1)]
      ring)
  exact ⟨M,hM,fun y hy => hm ⟨y,hy⟩⟩

end Compact

theorem growth_finite {Y J : Type} [TopologicalSpace Y] [Finite J]
    {K : J → Set Y} {a : J → Y → ℕ → ℂ}
    (hk : ∀ j, IsCompact (K j))
    (hg : ∀ j, ∃ g, GermSums (K j) g (a j)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j y, y ∈ K j → ∀ d, ‖a j y d‖ ≤ M^(d+1) := by
  choose M hM hm using fun j => growth_of_germs (hk j) (hg j).choose_spec
  obtain ⟨B,hB⟩ := Finite.bddAbove_range M
  refine ⟨max 1 B,le_max_left _ _,fun j y hy d => ?_⟩
  exact (hm j y hy d).trans (pow_le_pow_left₀ (zero_le_one.trans (hM j))
    ((hB (mem_range_self j)).trans (le_max_right _ _)) _)

open KT3.VectorJet KT3.JetEquations ANNS.ChapterIII.Hardy
open ANNS.ChapterIII.PowerSeries

namespace Cover
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J : Type} [Finite J] {U : J → Opens Y}
    [CompactSpace Y] [ConnectedSpace Y] (P : Cover D n U)
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv)
    {F : Coefficients U (Fin (r+1))} (hF : Formal A P.changes.coordinates F)

include cov nt hF in
theorem convergence_of_germs {I : Type} (j : I → J) (y : I → Y)
    (hy : ∀ w, y w ∈ U (j w)) {V : J → Set Y}
    (hv : ∀ w, y w ∈ closure (V (j w)))
    {Ω : Set (H r)} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hg : ∀ v ∈ Ω, ∀ k, ∃ g, GermSums (closure (V k)) g (fun p => sliceCoeff F k p v)) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ w d (a : Entries (Fin (r+1)) d), ‖blocks F (j w) (y w) d a‖ ≤ B^(d+1)) ∧
      ∀ t : ℝ, 0 < t → B*t < 1 →
        NormalOn t (fun d (p : I × H (r+1)) =>
          block (scalarCoeffs F (j p.1) (y p.1)) (d+1) (WithLp.toLp 2 p.2)) ∧
        NormalOn t (fun d (p : I × H (r+1)) =>
          Term (blocks F (j p.1) (y p.1) d) p.2) := by
  apply P.slice_convergence cov nt hF j y hy ho hne
  intro v hv'
  obtain ⟨M,hM,hb⟩ := growth_finite (a := fun k p => sliceCoeff F k p v)
    (K := fun k => closure (V k)) (fun _ => isClosed_closure.isCompact) (hg v hv')
  exact ⟨M,hM,fun w => hb _ _ (hv w)⟩

end Cover

end KT3.CI
end
#print axioms KT3.CI.recover_germ
#print axioms KT3.CI.growth_of_germs
#print axioms KT3.CI.growth_finite
#print axioms KT3.CI.Cover.convergence_of_germs
