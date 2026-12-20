import GeometricCircle

/-!
# Constant rescaling of the local data for Proposition 4.1

The covering, its transverse radii, and all coordinate changes remain fixed.
The coefficient bound and the norm of the constant terms scale together.
-/

open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion

namespace KT3.Leading
open KT3.PrincipalPart Metric ANNS.ChapterIII.FiberExpansion.Laurent
noncomputable section

variable {Y : TopCat.{0}} {I : Type} {U : I → Opens Y}
    {A : ComplexGeometry.Atlas Y} {a N : Edges U Torus}
    {ν : ℕ} {f : ℕ → I → Y → ℂ} {j k : I} {p : Y}

variable {R ρ M : ℝ} {V : I → Set Y}

theorem hol_scale {g : I → Y → ℂ} (h : Hol A U g) (c : ℂ) :
    Hol A U (fun j p => c * g j p) := by
  intro j p hp
  have hc : A.Good (fun _ => c) p := analyticAt_const
  exact hc.smul (h j p hp)

theorem HasValue.scale {g : I → Y → ℂ} (h : HasValue U g) (c : ℂ) (hc : c ≠ 0) :
    HasValue U (fun j p => c * g j p) := by
  obtain ⟨j, p, hp, hne⟩ := h
  exact ⟨j, p, hp, mul_ne_zero hc hne⟩

theorem supNorm_scale (U : I → Opens Y) (g : I → Y → ℂ) (c : ℂ)
    (hb : BddAbove (sizes U g)) : supNorm U (fun j p => c * g j p) = ‖c‖ * supNorm U g := by
  let h := fun j p => c * g j p
  have h0 : 0 ≤ supNorm U g := le_csSup hb (Set.mem_insert _ _)
  have hu : ∀ r ∈ sizes U h, r ≤ ‖c‖ * supNorm U g := by
    rintro r (rfl | ⟨j, p, hp, rfl⟩)
    · exact mul_nonneg (norm_nonneg _) h0
    · rw [show h j p = c * g j p from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_sup hb hp) (norm_nonneg _)
  have hb' : BddAbove (sizes U h) := ⟨_, hu⟩
  have hz : 0 ≤ supNorm U h := le_csSup hb' (Set.mem_insert _ _)
  refine le_antisymm (csSup_le ⟨0, Set.mem_insert _ _⟩ hu) ?_
  by_cases hc : c = 0
  · subst c
    rw [norm_zero, zero_mul]
    exact hz
  · have hp := norm_pos_iff.mpr hc
    rw [← le_div_iff₀' hp]
    refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
    rintro r (rfl | ⟨j, p, hmem, rfl⟩)
    · exact div_nonneg hz hp.le
    · rw [le_div_iff₀' hp, ← norm_mul]
      exact norm_le_sup hb' hmem

theorem value_scale (c : ℂ) (w : ℂ) :
    value ν (fun l j p => c * f l j p) j p w = c * value ν f j p w := by
  simp only [value, Finset.mul_sum, mul_assoc]

theorem CircleBound.scale (h : CircleBound U ν f ρ M) (c : ℂ) :
    CircleBound U ν (fun l j p => c * f l j p) ρ (‖c‖ * M) := by
  intro j p hp w hw
  have he : KT3.PrincipalPart.part ν (fun l => c * f (l+1) j p) w =
      c * KT3.PrincipalPart.part ν (fun l => f (l+1) j p) w := by
    simp only [KT3.PrincipalPart.part, Finset.mul_sum, mul_assoc]
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_left (h j p hp w hw) (norm_nonneg _)

def GeometricOverlap.scale (D : GeometricOverlap a N ν f j k p) (c : ℂ) :
    GeometricOverlap a N ν (fun l j p => c * f l j p) j k p where
  base := D.base
  L := D.L
  base_zero := D.base_zero
  base_cont := D.base_cont
  normal := D.normal
  ratio_cont := D.ratio_cont
  glue := by
    refine (D.glue.const_mul_left c).congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
    simp only [value_scale]
    ring

def ChartDisc.scale (D : ChartDisc a N ν f j k p R ρ) (c : ℂ) :
    ChartDisc a N ν (fun l j p => c * f l j p) j k p R ρ where
  toGeometricOverlap := D.toGeometricOverlap.scale c
  onRight := D.onRight
  coord := D.coord
  nonzero := D.nonzero
  pull l hl z hz := analyticAt_const.mul (D.pull l hl z hz)
  radius := D.radius

theorem MixedDiscs.scale (h : MixedDiscs a N ν f V R ρ) (c : ℂ) :
    MixedDiscs a N ν (fun l j p => c * f l j p) V R ρ := by
  intro j k p hj hk
  obtain ⟨D⟩ := h j k p hj hk
  exact ⟨D.scale c⟩

def Trace.scale {b : ℕ → ℂ} {t : ℂ} {z : ℕ → ℂ} (T : Trace ν b t z) (c : ℂ) :
    Trace ν (fun l => c * b l) t z where
  w := T.w
  c l n := c * T.c l n
  ratio := T.ratio
  coeff l hl := (T.coeff l hl).const_mul c

theorem Trace.eval_scale {b : ℕ → ℂ} {t : ℂ} {z : ℕ → ℂ} (T : Trace ν b t z)
    (c : ℂ) (n : ℕ) :
    eval ν (T.scale c).c (T.scale c).w n = c * eval ν T.c T.w n := by
  simp only [eval, Trace.scale, Finset.mul_sum, mul_assoc]

theorem Samples.scale {b : ℕ → ℂ} {t : ℂ} {z : ℕ → ℂ} {T : Trace ν b t z}
    (h : Samples (U := U) T f j) (c : ℂ) :
    Samples (U := U) (T.scale c) (fun l j p => c * f l j p) j := by
  filter_upwards [h] with n hn
  obtain ⟨p, hp, he⟩ := hn
  exact ⟨p, hp, fun l hl => congrArg (c * ·) (he l hl)⟩

def LaurentData.scale (D : LaurentData A a N ν) (c : ℂ) (hc : c ≠ 0) :
    LaurentData A a N ν where
  f l j p := c * D.f l j p
  hol l hl := hol_scale (D.hol l hl) c
  normalized := D.normalized.scale c hc
  overlap j k p hj hk := by
    obtain ⟨z, L, R, hz, sl, sr, hg⟩ := D.overlap j k p hj hk
    refine ⟨z, L.scale c, R.scale c, hz, sl.scale c, sr.scale c, ?_⟩
    have h := hg.const_mul c
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with n
    rw [Trace.eval_scale, Trace.eval_scale]
    ring

theorem residual_scale {g : I → Y → ℂ} (h : Residual U (transition a) g M) (c : ℂ) :
    Residual U (transition a) (fun j p => c * g j p) (‖c‖ * M) := by
  intro j k p hj hk
  rw [mul_left_comm, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h j k p hj hk) (norm_nonneg _)

end
end KT3.Leading

#print axioms KT3.Leading.hol_scale
#print axioms KT3.Leading.HasValue.scale
#print axioms KT3.Leading.supNorm_scale
#print axioms KT3.Leading.value_scale
#print axioms KT3.Leading.CircleBound.scale
#print axioms KT3.Leading.GeometricOverlap.scale
#print axioms KT3.Leading.ChartDisc.scale
#print axioms KT3.Leading.MixedDiscs.scale
#print axioms KT3.Leading.Trace.scale
#print axioms KT3.Leading.Trace.eval_scale
#print axioms KT3.Leading.Samples.scale
#print axioms KT3.Leading.LaurentData.scale
#print axioms KT3.Leading.residual_scale