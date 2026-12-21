import AxisIdealOrderFactor

/-! # Holomorphic corrections for unit conormal transitions -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open KT3.IdealSequence
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {j k : J} {p : Y}

/-- A unit linear part on the hypersurface gives a holomorphic correction
vanishing on the whole hypersurface germ. -/
theorem correction_at (h : P.UnitFrames) (hj : p ∈ U j) (hk : p ∈ U k)
    {t : ℂ} (ht : t * P.factor j k (i.val.base p) = 1) :
    ∃ a : X → ℂ, AX.Good a (i.val.base p) ∧ (∀ᶠ y in 𝓝 p, a (i.val.base y) = 0) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), t * P.w k x = (1 + a x) * P.w j x := by
  have hj' := (P.trace j p).mpr hj
  have hk' := (P.trace k p).mpr hk
  have hg : AX.Good (P.factor j k) (i.val.base p) :=
    Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _ ⟨hj',hk'⟩
  let a (x : X) := t * P.factor j k x - 1
  refine ⟨a,?_,?_,?_⟩
  · let x : X := i.val.base p
    have ha : AnalyticAt ℂ (P.factor j k ∘ (AX.chart x).e.symm) ((AX.chart x).e x) := hg
    exact (analyticAt_const (v := t) |>.mul ha).sub (analyticAt_const (v := (1 : ℂ)))
  · have hr : A.Good (P.factor j k ∘ i.val.base) p :=
      hg.comp (Atlas.regular_of_morphism i p)
    have he : ∀ᶠ y in 𝓝 p, ‖(P.factor j k ∘ i.val.base) y‖ = 1 := by
      filter_upwards [(U j ⊓ U k).isOpen.eventually_mem (show p ∈ U j ⊓ U k from ⟨hj,hk⟩)]
        with y hy using h j k y hy.1 hy.2
    filter_upwards [HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness.near_constant hr he]
      with y hy
    exact sub_eq_zero.mpr ((congrArg (t * ·) hy).trans ht)
  · filter_upwards [op_eq (P.frame j) (P.frame k) hj' hk'] with x hx
    have e : P.w k x = P.factor j k x * P.w j x := hx
    rw [e]
    unfold a
    ring

theorem firstOrder_of_unit (h : P.UnitFrames) : P.FirstOrder := by
  intro j k p hj hk
  let r := P.factor j k (i.val.base p)
  have hu : ‖r‖ = 1 := h j k p hj hk
  have hn : r ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  obtain ⟨a,ha,hz,he⟩ := P.correction_at h hj hk (inv_mul_cancel₀ hn)
  exact ⟨r⁻¹,a,by rw [norm_inv,hu,inv_one],ha.continuousAt,hz.self_of_nhds,he⟩

theorem firstOrder_iff_unit : P.FirstOrder ↔ P.UnitFrames :=
  ⟨P.unit_of_firstOrder,P.firstOrder_of_unit⟩

/-- The error after subtracting the linear term is the square of the
chosen equation times a holomorphic germ, including at the divisor. -/
theorem quadratic_at (h : P.UnitFrames) (hj : p ∈ U j) (hk : p ∈ U k)
    {t : ℂ} (ht : t * P.factor j k (i.val.base p) = 1) :
    ∃ u : X → ℂ, AX.Good u (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), t * P.w k x - P.w j x = P.w j x ^ 2 * u x := by
  obtain ⟨a,ha,hz,he⟩ := P.correction_at h hj hk ht
  obtain ⟨u,hu,hd⟩ := P.divides_at hj ha hz
  refine ⟨u,hu,?_⟩
  filter_upwards [he,hd] with x h₁ h₂
  rw [h₁,h₂]
  ring

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.correction_at
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.firstOrder_of_unit
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.firstOrder_iff_unit
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.quadratic_at
