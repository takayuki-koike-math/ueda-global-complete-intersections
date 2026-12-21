import CorrectionStages
import AxisIdealOrderFactor

/-! # Division and cancellation of powers of the transverse equation -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open KT3.IdealSequence KT3.Primitive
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
    {j : J} {p : Y}

theorem divide_axis (hj : p ∈ U j) {g : X → ℂ} (hg : AX.Good g (i.val.base p))
    (hz : ∀ᶠ y in 𝓝 p, g (i.val.base y) = 0) :
    ∃ b : X → ℂ, AX.Good b (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), g x = P.w j x * b x := by
  obtain ⟨b,hb,he⟩ := P.divides_at hj hg hz
  exact ⟨b,hb,he.mono fun _ h => h.trans (mul_comm _ _)⟩

theorem axis_coordinate (hj : p ∈ U j) :
    (P.w j ∘ (P.c j).symm) =ᶠ[𝓝 (P.z j p)] ⇑(normalCoord n) := by
  have h := P.inside hj
  filter_upwards [((P.c j).tendsto_symm h).eventually
    ((P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj)),
    (P.c j).open_target.eventually_mem ((P.c j).map_source h)] with z hz ht
  have he := P.last j _ hz
  rw [(P.c j).right_inv ht] at he
  exact he

theorem cancel_axis (hj : p ∈ U j) {g : X → ℂ} (hg : AX.Good g (i.val.base p))
    (d : ℕ) (hz : ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ^ d * g x = 0) :
    g (i.val.base p) = 0 := by
  by_contra hn
  have ht := (P.c j).tendsto_symm (P.inside hj)
  have ha : ∀ᶠ z in 𝓝 (P.z j p), normalCoord n z = 0 := by
    filter_upwards [P.axis_coordinate hj,ht.eventually hz,
      ht.eventually (hg.continuousAt.eventually_ne hn)] with z he h hne
    by_contra h'
    exact (mul_ne_zero (pow_ne_zero d (he.trans_ne h')) hne) h
  obtain ⟨z,hz',hne⟩ := nhdsWithin_neBot.mp (dense (P.z j p)) ha
  exact hne hz'

theorem order_factor (hj : p ∈ U j) {g : X → ℂ} (hg : AX.Good g (i.val.base p))
    {d : ℕ} (ho : g =O[𝓝 (show X from i.val.base p)] (fun x => P.w j x ^ d)) :
    ∃ b : X → ℂ, AX.Good b (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), g x = P.w j x ^ d * b x := by
  have h := P.inside hj
  obtain ⟨a,ha,he⟩ := LaurentDivide.factor_of_power
    ((Atlas.good_iff (P.ambient j) h).mp hg) (P.variable_hol hj hj) (m := d)
    (ho.comp_tendsto ((P.c j).tendsto_symm h))
  refine ⟨a ∘ P.c j,(Atlas.good_iff (P.ambient j) h).mpr ?_,?_⟩
  · apply ha.congr
    filter_upwards [(P.c j).open_target.eventually_mem ((P.c j).map_source h)] with z hz
    rw [Function.comp_apply,Function.comp_apply,(P.c j).right_inv hz]
  · filter_upwards [((P.c j).continuousAt h).eventually he,
      (P.c j).open_source.eventually_mem h] with x hx hs
    simpa only [Function.comp_apply,variableAt,(P.c j).left_inv hs] using hx

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.divide_axis
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.axis_coordinate
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.cancel_axis
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.order_factor
