import ProductCharts
import ProductSections

/-! # Laurent data from local numerators before choosing a family

Both the coefficients and the positive-order remainders are read in the
same product coordinates as the defining functions. This construction
does not presuppose any of the overlap tests on the truncated sections.
-/
open CategoryTheory Filter TopologicalSpace Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open scoped Topology Classical
open KT3.IdealSequence KT3.Leading
noncomputable section
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)

def w (j : J) := Atlas.extend (eqn (P.frame j))

def coef (ν : ℕ) (v : J → X → ℂ) (l : ℕ) (j : J) (y : Y) :=
  chartCoeff ν (P.c j) (P.d j) (v j) l y

def sectionTerm (ν : ℕ) (v : J → X → ℂ) (j : J) (x : X) :=
  value ν (P.coef ν v) j (P.projectBase j x) (P.w j x)

theorem scalar_axis {p : Y} {j : J} (hj : p ∈ O j) :
    scalarBlocks n (P.c j (i.val.base p)) = (P.d j p,0) :=
  Prod.ext (P.first j p hj) (P.on_axis hj)

theorem holCoef (ν : ℕ) (v : J → X → ℂ)
    (hv : ∀ j x, x ∈ P.W j → AX.Good (v j) x) (l : ℕ) : Hol A O (P.coef ν v l) := by
  intro j p hj
  exact chartCoeff_hol (P.c j) (P.d j) (v j) ν l (P.ambient j) (P.inside hj)
    (hv j _ ((P.trace j p).mpr hj)) (P.axis j) (P.sub j hj) (P.scalar_axis hj)

/-- The next iterated normal quotient provides the continuous remainder. -/
theorem sectionTail (ν : ℕ) (v s : J → X → ℂ)
    (hv : ∀ j x, x ∈ P.W j → AX.Good (v j) x)
    (hpole : ∀ j x, x ∈ P.W j → P.w j x ≠ 0 → v j x = P.w j x ^ ν * s j x)
    {p : Y} {j : J} (hj : p ∈ O j) :
    ∃ R : X → ℂ, ContinuousAt R (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 →
        s j x - P.sectionTerm ν v j x = P.w j x * R x := by
  let T := scalarBlocks n ∘ P.c j
  let f := chartNumerator (P.c j) (v j)
  have h₀ : T (i.val.base p) = (P.d j p,0) := P.scalar_axis hj
  have hj' := (P.trace j p).mpr hj
  have ht : ContinuousAt T (i.val.base p) :=
    (scalarBlocks n).continuous.continuousAt.comp ((P.c j).continuousAt (P.inside hj))
  have hf : AnalyticAt ℂ f (P.d j p,0) := by
    rw [← h₀]
    exact chartNumerator_hol (P.c j) (v j) (P.ambient j) (P.inside hj) (hv j _ hj')
  refine ⟨(LaurentDivide.shift^[ν+1] f) ∘ T,?_,?_⟩
  · apply ContinuousAt.comp _ ht
    rw [h₀]
    exact (LaurentDivide.analytic_iterate hf _).continuousAt
  filter_upwards [(P.W j).isOpen.mem_nhds hj'] with x hx hn
  have he : T x = (P.d j (P.projectBase j x),P.w j x) :=
    Prod.ext (P.project hx).2.symm (P.last j x hx).symm
  have h : s j x = f (T x) * (P.w j x)⁻¹ ^ ν := by
    change s j x = chartNumerator (P.c j) (v j) (scalarBlocks n (P.c j x)) * _
    rw [chartNumerator_read _ _ (P.src j hx),hpole j x hx hn,inv_pow,
      mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ hn),one_mul]
  rw [h,Function.comp_apply,he,LaurentDivide.expansion ν f _ hn]
  change P.sectionTerm ν v j x + _ - P.sectionTerm ν v j x = _
  rw [add_sub_cancel_left]

/-- Truncation preserves the full first-order overlap estimate. -/
theorem truncate (ν : ℕ) (v s : J → X → ℂ)
    (hv : ∀ j x, x ∈ P.W j → AX.Good (v j) x)
    (hpole : ∀ j x, x ∈ P.W j → P.w j x ≠ 0 → v j x = P.w j x ^ ν * s j x)
    {p : Y} {j k : J} (hj : p ∈ O j) (hk : p ∈ O k) (t : ℂ)
    (ho : (fun x => t * s k x - s j x) =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j) :
    (fun x => t * P.sectionTerm ν v k x - P.sectionTerm ν v j x)
      =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j := by
  obtain ⟨Rj,hRj,hj'⟩ := P.sectionTail ν v s hv hpole hj
  obtain ⟨Rk,hRk,hk'⟩ := P.sectionTail ν v s hv hpole hk
  have aj := (P.trace j p).mpr hj
  have ak := (P.trace k p).mpr hk
  have hL : ContinuousAt (P.factor j k) (i.val.base p) :=
    (Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _ ⟨aj,ak⟩).continuousAt
  have hw : ∀ᶠ x in 𝓝 (show X from i.val.base p),
      P.w k x = P.w j x * P.factor j k x := by
    filter_upwards [op_eq (P.frame j) (P.frame k) aj ak] with x hx
    exact hx.trans (mul_comm _ _)
  refine GeometricOverlap.glue_of_tails hL hw
    (GeometricOverlap.isBigO_of_quotient hRj hj') ?_ ho
  apply (GeometricOverlap.isBigO_of_quotient hRk hk').mono
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  filter_upwards [self_mem_nhdsWithin,
    (op_eq (P.frame k) (P.frame j) ak aj).filter_mono nhdsWithin_le_nhds] with x hn he hzero
  exact hn (he.trans (by rw [Pi.mul_apply,
    show Atlas.extend (eqn (P.frame k)) x = 0 from hzero,mul_zero]))

end KT3.SerreRestriction.StepTwo.ProductCover
end
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.scalar_axis
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.holCoef
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.sectionTail
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.truncate
