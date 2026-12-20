import LocalDisk

/-! # Boundary densities and signed residues on a local normal disk

The integrands below use the original data on a chart. A reading is needed
only in the proof. The sign for the exterior boundary agrees with that for
the positive boundary after moving the test one-form before the pole.
-/
namespace KT3.Normal.LocalDisk
open ANNS.ScalarExteriorProduct Step2Flat
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {r R s : ℝ} (D : LocalDisk X E d R)

/-- Horizontal restriction of the numerator at the center. -/
def center (x : X) := D.u (x,0) (D.h (x,0))

/-- Velocity of the actual angular parametrization. -/
def velocity (s : ℝ) (x : X) (t : ℝ) : E :=
  D.vertical (x,s • dir t) (s • (Complex.I * dir t))

variable [FiniteDimensional ℝ E]

/-- Positive circle, with the test one-form preceding the logarithmic pole. -/
def positive (s : ℝ) (x : X) (t : ℝ) : ℂ :=
  (-(D.w x (s • dir t))⁻¹ • left (D.dw (x,s • dir t)) (D.u (x,s • dir t)))
    (Matrix.vecCons (D.velocity s x t) (D.h (x,s • dir t)))

/-- Exterior boundary. The angular vector is clockwise. -/
def exterior (s : ℝ) (x : X) (t : ℝ) : ℂ :=
  ((D.w x (s • dir t))⁻¹ • left (D.dw (x,s • dir t)) (D.u (x,s • dir t)))
    (Matrix.vecCons (-(D.velocity s x t)) (D.h (x,s • dir t)))

/-- Positive circle, with dw/w in the first slot. -/
def logFirst (s : ℝ) (x : X) (t : ℝ) : ℂ :=
  ((D.w x (s • dir t))⁻¹ • left (D.dw (x,s • dir t)) (D.u (x,s • dir t)))
    (Matrix.vecCons (D.velocity s x t) (D.h (x,s • dir t)))

theorem logFirst_eq (s : ℝ) (x : X) (t : ℝ) :
    D.logFirst s x t = -D.positive s x t := by
  simp only [logFirst,positive,ContinuousAlternatingMap.smul_apply,smul_eq_mul,neg_mul,neg_neg]

namespace Reading

variable {D} (B : Reading D r)

omit [FiniteDimensional ℝ E] in
theorem center_eq : B.F.patch.theta = D.center := by
  have h : ‖(0 : ℂ)‖ ≤ r := norm_zero.trans_le (B.C.pos.le.trans_eq B.size)
  funext x
  change B.F.u (x,0) (B.F.h (x,0)) = _
  rw [B.uu x _ h,B.hh x _ h]
  rfl

/-- A trace whose frame and two forms are definitionally those of the original chart. -/
def trace (hs : 0 ≤ s) (hb : s ≤ r) (x : X) (t : ℝ) : Trace B.F.patch E s x t := by
  have h := (angular_norm hs t).trans_le hb
  let A := B.F.trace hs (hb.trans_eq B.size.symm) x t
  refine {
    a := D.vertical (x,s • dir t) (Complex.I * dir t)
    h := D.h (x,s • dir t)
    dw := D.dw (x,s • dir t)
    u := D.u (x,s • dir t)
    angular := ?_
    tangent := ?_
    horizontal := ?_
    mixed := ?_ }
  · rw [← B.dd x _ h,← B.vv x _ h]
    exact A.angular
  · rw [← B.uu x _ h,← B.hh x _ h]
    exact A.tangent
  · rw [← B.dd x _ h,← B.hh x _ h]
    exact A.horizontal
  · rw [← B.uu x _ h,← B.hh x _ h,← B.vv x _ h]
    exact A.mixed

theorem positive_raw (hs : 0 ≤ s) (hb : s ≤ r) (x : X) (t : ℝ) :
    D.positive s x t = B.F.patch.raw s x t := by
  have h := (angular_norm hs t).trans_le hb
  rw [← (B.F.trace hs (hb.trans_eq B.size.symm) x t).positive_raw]
  simp only [positive,velocity,Trace.positive,DiskForms.patch,DiskForms.trace,
    DiskForms.angle,DiskForms.pos,B.eqn x _ h,B.dd x _ h,B.uu x _ h,B.vv x _ h,
    B.hh x _ h,map_smul]

theorem exterior_raw (hs : 0 ≤ s) (hb : s ≤ r) (x : X) (t : ℝ) :
    D.exterior s x t = B.F.patch.raw s x t := by
  have h := (angular_norm hs t).trans_le hb
  rw [← (B.F.trace hs (hb.trans_eq B.size.symm) x t).exterior_raw]
  simp only [exterior,velocity,Trace.exterior,DiskForms.patch,DiskForms.trace,
    DiskForms.angle,DiskForms.pos,B.eqn x _ h,B.dd x _ h,B.uu x _ h,B.vv x _ h,
    B.hh x _ h,map_smul]

theorem logFirst_raw (hs : 0 ≤ s) (hb : s ≤ r) (x : X) (t : ℝ) :
    D.logFirst s x t = -B.F.patch.raw s x t := by
  rw [D.logFirst_eq,B.positive_raw hs hb]

theorem near_zero :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), D.positive s = B.F.patch.raw s ∧
      D.exterior s = B.F.patch.raw s ∧ D.logFirst s = -B.F.patch.raw s := by
  have hr : 0 < r := B.C.pos.trans_eq B.size
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with s hs hb
  have h : 0 ≤ s := le_of_lt hs
  have h' : s ≤ r := le_of_lt hb
  exact ⟨funext fun x => funext (B.positive_raw h h' x),
    funext fun x => funext (B.exterior_raw h h' x),
    funext fun x => funext (B.logFirst_raw h h' x)⟩

end Reading

/-- The limiting density also holds for moving base points and angles,
before integration or any compactness assumption on the whole base. -/
theorem density_limit [LocallyCompactSpace X] [FirstCountableTopology X]
    (hR : 0 < R) {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} {y : ι → X} {a : ι → ℝ}
    {x : X} {t : ℝ} (hρ : Tendsto ρ l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 x))
    (ha : Tendsto a l (𝓝 t)) :
    Tendsto (fun j => D.positive (ρ j) (y j) (a j)) l (𝓝 (-Complex.I * D.center x)) ∧
    Tendsto (fun j => D.exterior (ρ j) (y j) (a j)) l (𝓝 (-Complex.I * D.center x)) ∧
    Tendsto (fun j => D.logFirst (ρ j) (y j) (a j)) l (𝓝 (Complex.I * D.center x)) := by
  obtain ⟨B⟩ := D.reading (half_pos hR) (half_lt_self hR)
  have h := (B.F.patch.continuous_scaled.tendsto ((0,x),t)).comp
    (((hρ.mono_right nhdsWithin_le_nhds).prodMk_nhds hy).prodMk_nhds ha)
  have hr : Tendsto (fun j => B.F.patch.raw (ρ j) (y j) (a j)) l
      (𝓝 (-Complex.I * D.center x)) := by
    simp only [B.F.patch.clamp_eq le_rfl B.C.pos.le,Patch.scaled_zero,B.center_eq] at h
    apply h.congr'
    filter_upwards [hρ.eventually self_mem_nhdsWithin,
      hρ.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds B.C.pos))] with j hj hj'
    have hs : 0 < ρ j := hj
    have hb : ρ j < B.F.patch.R := hj'
    simp only [comp_apply,B.F.patch.clamp_eq hs.le hb.le,Patch.raw_eq _ hs.ne']
  have h₀ := hρ.eventually B.near_zero
  refine ⟨hr.congr' ?_,hr.congr' ?_,?_⟩
  · filter_upwards [h₀] with j hj
    rw [hj.1]
  · filter_upwards [h₀] with j hj
    rw [hj.2.1]
  · have hn := hr.neg
    rw [neg_mul,neg_neg] at hn
    apply hn.congr'
    filter_upwards [h₀] with j hj
    rw [hj.2.2]
    rfl

section Measured
variable [MeasurableSpace X] (μ : Measure X)

/-- The angular integral is taken first. The partition weight belongs to u. -/
def integrate (f : ℝ → X → ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ x, ∫ t in Icc (0 : ℝ) (2 * Real.pi), f s x t ∂volume ∂μ

namespace Reading

variable {D} (B : Reading D r)

theorem positive_integral (hs : 0 ≤ s) (hb : s ≤ r) :
    integrate μ D.positive s = B.F.patch.radialIntegral μ s := by
  simp only [integrate,Patch.radialIntegral,B.positive_raw hs hb]

theorem exterior_integral (hs : 0 ≤ s) (hb : s ≤ r) :
    integrate μ D.exterior s = B.F.patch.radialIntegral μ s := by
  simp only [integrate,Patch.radialIntegral,B.exterior_raw hs hb]

theorem logFirst_integral (hs : 0 ≤ s) (hb : s ≤ r) :
    integrate μ D.logFirst s = -B.F.patch.radialIntegral μ s := by
  simp only [integrate,Patch.radialIntegral,B.logFirst_raw hs hb,integral_neg]

end Reading

variable [LocallyCompactSpace X] [FirstCountableTopology X] [OpensMeasurableSpace X]
    [CompactSpace X] [IsFiniteMeasure μ]

theorem positive_limit (hR : 0 < R) :
    Tendsto (integrate μ D.positive) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, D.center x ∂μ)) := by
  obtain ⟨B⟩ := D.reading (half_pos hR) (half_lt_self hR)
  rw [← B.center_eq]
  apply (B.F.patch.residue_limit μ).congr'
  filter_upwards [B.near_zero] with s hs
  simp only [integrate,Patch.radialIntegral,hs.1]

theorem exterior_limit (hR : 0 < R) :
    Tendsto (integrate μ D.exterior) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, D.center x ∂μ)) := by
  obtain ⟨B⟩ := D.reading (half_pos hR) (half_lt_self hR)
  rw [← B.center_eq]
  apply (B.F.patch.residue_limit μ).congr'
  filter_upwards [B.near_zero] with s hs
  simp only [integrate,Patch.radialIntegral,hs.2.1]

theorem logFirst_limit (hR : 0 < R) :
    Tendsto (integrate μ D.logFirst) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ∫ x, D.center x ∂μ)) := by
  have h := (D.positive_limit μ hR).neg
  have he : integrate μ D.logFirst = fun s => -integrate μ D.positive s := by
    funext s
    simp only [integrate,logFirst_eq,integral_neg]
  rw [he]
  simpa only [neg_mul,neg_neg] using h


/-- Product measure for a single half-open turn. -/
def periodMeasure (μ : Measure X) :=
  μ.prod (volume.restrict (Ico (0 : ℝ) (2 * Real.pi)))

def periodIntegral (f : ℝ → X → ℝ → ℂ) (s : ℝ) :=
  ∫ p : X × ℝ, f s p.1 p.2 ∂periodMeasure μ

omit [LocallyCompactSpace X] [FirstCountableTopology X] in
theorem integrable_period {f : X × ℝ → ℂ} (hf : Continuous f) :
    Integrable f (periodMeasure μ) := by
  have h : IntegrableOn f (univ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (μ.prod volume) :=
    hf.continuousOn.integrableOn_compact' (isCompact_univ.prod isCompact_Icc)
      (MeasurableSet.univ.prod measurableSet_Icc)
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  simpa only [periodMeasure,Measure.restrict_congr_set Ico_ae_eq_Icc] using h

omit [LocallyCompactSpace X] [FirstCountableTopology X] [OpensMeasurableSpace X] [CompactSpace X]
  [TopologicalSpace X] in
theorem period_eq (f : ℝ → X → ℝ → ℂ) (s : ℝ)
    (hf : Integrable (uncurry (f s)) (periodMeasure μ)) :
    periodIntegral μ f s = integrate μ f s := by
  have h := integral_prod _ hf
  simpa only [periodIntegral,integrate,periodMeasure,uncurry,integral_Icc_eq_integral_Ico] using h

namespace Reading
variable {D} (B : Reading D r)

omit [OpensMeasurableSpace X] [CompactSpace X] [IsFiniteMeasure μ]
  [FiniteDimensional ℝ E] [MeasurableSpace X] in
theorem continuous_raw (hs : 0 < s) (hb : s ≤ r) :
    Continuous (uncurry (B.F.patch.raw s)) := by
  have hr : s ≤ B.F.patch.R := hb.trans_eq B.size.symm
  have h := B.F.patch.continuous_scaled.comp
    ((continuous_const (y := s) |>.prodMk (continuous_fst (X := X) (Y := ℝ))).prodMk continuous_snd)
  change Continuous (fun p : X × ℝ => B.F.patch.raw s p.1 p.2)
  simpa only [comp_def,B.F.patch.clamp_eq hs.le hr,Patch.raw_eq _ hs.ne'] using h

include B in
theorem integrable (hs : 0 < s) (hb : s ≤ r) :
    Integrable (uncurry (D.positive s)) (periodMeasure μ) ∧
      Integrable (uncurry (D.exterior s)) (periodMeasure μ) ∧
      Integrable (uncurry (D.logFirst s)) (periodMeasure μ) := by
  have h := integrable_period μ (B.continuous_raw hs hb)
  rw [show D.positive s = B.F.patch.raw s from funext fun x => funext (B.positive_raw hs.le hb x),
    show D.exterior s = B.F.patch.raw s from funext fun x => funext (B.exterior_raw hs.le hb x),
    show D.logFirst s = -B.F.patch.raw s from funext fun x => funext (B.logFirst_raw hs.le hb x)]
  exact ⟨h,h,h.neg⟩

end Reading

theorem period_agrees (hR : 0 < R) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      integrate μ D.positive s = periodIntegral μ D.positive s ∧
      integrate μ D.exterior s = periodIntegral μ D.exterior s ∧
      integrate μ D.logFirst s = periodIntegral μ D.logFirst s := by
  obtain ⟨B⟩ := D.reading (half_pos hR) (half_lt_self hR)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hR))]
    with s hs hb
  obtain ⟨h₁,h₂,h₃⟩ := B.integrable μ (show 0 < s from hs) (le_of_lt hb)
  exact ⟨(period_eq μ _ _ h₁).symm,(period_eq μ _ _ h₂).symm,(period_eq μ _ _ h₃).symm⟩

theorem positive_period_limit (hR : 0 < R) :
    Tendsto (periodIntegral μ D.positive) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, D.center x ∂μ)) :=
  (D.positive_limit μ hR).congr' ((D.period_agrees μ hR).mono fun _ h => h.1)

theorem exterior_period_limit (hR : 0 < R) :
    Tendsto (periodIntegral μ D.exterior) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, D.center x ∂μ)) :=
  (D.exterior_limit μ hR).congr' ((D.period_agrees μ hR).mono fun _ h => h.2.1)

theorem logFirst_period_limit (hR : 0 < R) :
    Tendsto (periodIntegral μ D.logFirst) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ∫ x, D.center x ∂μ)) :=
  (D.logFirst_limit μ hR).congr' ((D.period_agrees μ hR).mono fun _ h => h.2.2)

end Measured
end
end KT3.Normal.LocalDisk

#print axioms KT3.Normal.LocalDisk.Reading.trace
#print axioms KT3.Normal.LocalDisk.density_limit
#print axioms KT3.Normal.LocalDisk.Reading.center_eq
#print axioms KT3.Normal.LocalDisk.Reading.positive_raw
#print axioms KT3.Normal.LocalDisk.Reading.exterior_raw
#print axioms KT3.Normal.LocalDisk.Reading.near_zero
#print axioms KT3.Normal.LocalDisk.positive_limit
#print axioms KT3.Normal.LocalDisk.exterior_limit
#print axioms KT3.Normal.LocalDisk.logFirst_limit
#print axioms KT3.Normal.LocalDisk.Reading.integrable
#print axioms KT3.Normal.LocalDisk.positive_period_limit
#print axioms KT3.Normal.LocalDisk.exterior_period_limit
#print axioms KT3.Normal.LocalDisk.logFirst_period_limit