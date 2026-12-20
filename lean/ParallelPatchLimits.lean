import RotatedParallel
import QuotientDisc

/-! # Uniform estimates for the coefficients in the adapted parallel chart -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.LaurentFamily
open Leading Laurent Set ComplexGeometry Step2Flat
noncomputable section

variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    {d : ℕ}

theorem HolBase.continuousAt {f : PolydiscSpace d → Y} {z : PolydiscSpace d}
    (h : HolBase A f z) : ContinuousAt f z := by
  obtain ⟨a,_,hz,hs,hf⟩ := h
  have hc := (a.e.continuousAt_symm (a.e.map_source hz)).comp
    (f := a.e ∘ f) hf.continuousAt
  exact hc.congr (hs.mono fun _ hx => a.e.left_inv hx)

namespace AdaptedLaurent

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : AdaptedLaurent F E)
    {α β : ℕ → E → Form E 1} {p : ℕ}
    (T : ∀ m, TubeFrame D.U (α m) (β m)) (N : ∀ m, D.Numerator (β m) p)

omit [FiniteDimensional ℝ E] in
theorem τ_limit {j : J} (hj : D.origin ∈ O j) :
    Tendsto (fun m => (D.localGauge s b hb m (T m)).τ j) atTop (𝓝 1) :=
  (hb j).transition_error (hb D.k) hj D.mem

variable [LocallyCompactSpace Y]

/-- Compact subsets away from the divisor supply a uniform lower bound for
the modulus of the defining function, and a compact set of base coordinates. -/
theorem q_limit {j : J} (hj : j ∈ D.active) {K : Set E} (hK : IsCompact K) (hs : K ⊆ D.V) :
    TendstoUniformlyOn (fun m => (D.patch s b hb m (T m) (N m)).q j)
      (fun _ => 1) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  by_cases hn : K.Nonempty
  · have hz := D.smoothz.continuousOn.mono (hs.trans D.sub)
    have hc : ContinuousOn (D.base j ∘ D.z) K := fun y hy =>
      (D.baseHol j hj y (hs hy)).continuousAt.comp_continuousWithinAt (hz y hy)
    have hw : ContinuousOn (D.w j ∘ D.z) K := fun y hy =>
      (D.eqn j y (D.sub (hs hy))).continuousAt.comp_continuousWithinAt (hz y hy)
    obtain ⟨x,hx,hl⟩ := hK.exists_isMinOn hn hw.norm
    have hd : 0 < ‖D.w j (D.z x)‖ := norm_pos_iff.mpr (D.away j x (hs hx))
    have hi : (D.base j ∘ D.z) '' K ⊆ ↑(O j) := by
      rintro _ ⟨y,hy,rfl⟩
      exact D.maps j hj y (hs hy)
    filter_upwards [(hb j).exterior (hK.image_of_continuousOn hc) hi hd hε] with m hm
    intro y hy
    rw [dist_comm,dist_eq_norm,D.patch_q]
    exact hm _ (mem_image_of_mem _ hy) _ (hl hy)
  · exact Eventually.of_forall fun _ y hy => False.elim (hn ⟨y,hy⟩)

/-- The closed transverse discs need only have a compact set of boundary
values disjoint from the divisor. They may meet it in their interiors. -/
structure Discs (j : J) (Z : Type) [TopologicalSpace Z] where
  radius : ℝ
  positive : 0 < radius
  disc : Z → ℂ → E
  inside : ∀ x w, ‖w‖ ≤ radius → disc x w ∈ D.U
  hol : ∀ x, AnalyticOnNhd ℂ (D.z ∘ disc x) (closedBall 0 radius)
  edge : ∀ x w, ‖w‖ = radius → disc x w ∈ D.V
  continuous : ContinuousOn (Function.uncurry disc) (univ ×ˢ sphere 0 radius)
  parameter : ∀ x w, ‖w‖ = radius → D.w j (D.z (disc x w)) = w

namespace Discs
variable {D} {j : J} {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (P : D.Discs j Z)

theorem outer {l : J} (hl : l ∈ D.active) :
    OuterOne atTop P.radius (fun m x w => (D.patch s b hb m (T m) (N m)).q l (P.disc x w)) := by
  let K := Function.uncurry P.disc '' (univ ×ˢ sphere 0 P.radius)
  have hK : IsCompact K :=
    (isCompact_univ.prod (isCompact_sphere _ _)).image_of_continuousOn P.continuous
  have hs : K ⊆ D.V := by
    rintro _ ⟨⟨x,w⟩,hx,rfl⟩
    exact P.edge x w (mem_sphere_zero_iff_norm.mp hx.2)
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (D.q_limit s b hb T N hl hK hs) ε hε]
    with m hm
  intro x w hw
  rw [← dist_eq_norm,dist_comm]
  exact hm _ ⟨(x,w),⟨mem_univ _,mem_sphere_zero_iff_norm.mpr hw⟩,rfl⟩

theorem r_limit (hj : j ∈ D.active) (hk : D.k ∈ D.active) (ho : D.origin ∈ O j)
    {K : Set E} (hs : ∀ y ∈ K, ∃ x w, ‖w‖ ≤ P.radius ∧ P.disc x w = y) :
    TendstoUniformlyOn (fun m => (D.patch s b hb m (T m) (N m)).r j)
      (fun _ => 0) atTop K := by
  let L := fun m => D.patch s b hb m (T m) (N m)
  have ha : ∀ m x, AnalyticOnNhd ℂ ((L m).r j ∘ P.disc x) (closedBall 0 P.radius) := by
    intro m x w hw
    have hy := P.inside x w (mem_closedBall_zero_iff.mp hw)
    have hR : AnalyticAt ℂ (D.R (s m).q j) ((D.z ∘ P.disc x) w) :=
      D.quotientHol (s m).q j hj _ hy
    have h := hR.comp (P.hol x w hw)
    exact analyticAt_const.mul (analyticAt_const.mul h)
  have he : ∀ m x w, ‖w‖ = P.radius → ((L m).r j ∘ P.disc x) w =
      ((L m).gauge.τ j * (L m).q D.k (P.disc x w) - (L m).q j (P.disc x w)) / w := by
    intro m x w hw
    have h := (L m).toParallel.quotient j hj (P.disc x w) (P.edge x w hw)
    have hne : w ≠ 0 := norm_pos_iff.mp (P.positive.trans_eq hw.symm)
    apply (eq_div_iff hne).mpr
    rw [Function.comp_apply,mul_comm]
    exact (congrArg (fun t => t * (L m).r j (P.disc x w)) (P.parameter x w hw).symm).trans h.symm
  have ht : OuterOne atTop P.radius (fun m (_ : Z) (_ : ℂ) => (L m).gauge.τ j) := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (D.τ_limit s b hb T ho) _ hε] with m hm
    intro _ _ _
    exact (dist_eq_norm _ _).symm.trans_lt hm
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [quotient_disc_limit P.positive ha he (P.outer s b hb T N hj)
    (P.outer s b hb T N hk) ht ε hε] with m hm
  intro y hy
  obtain ⟨x,w,hw,rfl⟩ := hs y hy
  rw [dist_zero_left]
  exact hm x w hw

end Discs
end AdaptedLaurent
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.HolBase.continuousAt
#print axioms KT3.LaurentFamily.AdaptedLaurent.τ_limit
#print axioms KT3.LaurentFamily.AdaptedLaurent.q_limit
#print axioms KT3.LaurentFamily.AdaptedLaurent.Discs.outer
#print axioms KT3.LaurentFamily.AdaptedLaurent.Discs.r_limit
