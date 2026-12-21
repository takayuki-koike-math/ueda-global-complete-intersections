import JetDivision

/-! # The first derivative and second-order divisibility at the zero section -/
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

/-- The restriction of the quotient by the first transverse power is the
normal derivative in the chart. This works for every analytic numerator,
without a global choice of quotient. -/
theorem read_derivative (hj : p ∈ U j) {g b : X → ℂ}
    (hb : AX.Good b (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p), g x = P.w j x * b x) :
    fderiv ℂ (g ∘ (P.c j).symm) (P.z j p) =
      b (i.val.base p) • normalCoord n := by
  have h := P.inside hj
  have hg : g ∘ (P.c j).symm =ᶠ[𝓝 (P.z j p)]
      fun z => normalCoord n z * (b ∘ (P.c j).symm) z := by
    filter_upwards [P.axis_coordinate hj,((P.c j).tendsto_symm h).eventually he] with z hw hz
    exact hz.trans (congrArg (· * b ((P.c j).symm z)) hw)
  have ha : AnalyticAt ℂ (b ∘ (P.c j).symm) (P.z j p) := (Atlas.good_iff (P.ambient j) h).mp hb
  have ht : (P.c j).symm (P.z j p) = i.val.base p := (P.c j).left_inv h
  have hd := ((normalCoord n).hasFDerivAt (x := P.z j p)).mul ha.differentiableAt.hasFDerivAt
  rw [hg.fderiv_eq]
  refine hd.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [P.on_axis hj,ht]

theorem divide_two (hj : p ∈ U j) {g : X → ℂ} (hg : AX.Good g (i.val.base p))
    (hz : ∀ᶠ y in 𝓝 p, g (i.val.base y) = 0)
    (hd : ∀ᶠ y in 𝓝 p, fderiv ℂ (g ∘ (P.c j).symm) (P.z j y) = 0) :
    ∃ b : X → ℂ, AX.Good b (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), g x = P.w j x ^ 2 * b x := by
  obtain ⟨a,ha,he⟩ := P.divide_axis hj hg hz
  have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
    i.val.base.hom.continuous.continuousAt
  have hv : ∀ᶠ y in 𝓝 p, a (i.val.base y) = 0 := by
    filter_upwards [(U j).isOpen.eventually_mem hj,hd,ht.eventually ha.near,
      ht.eventually (eventually_eventually_nhds.mpr he)] with y hy hd' ha' he'
    change fderiv ℂ (g ∘ (P.c j).symm) (P.z j y) = 0 at hd'
    rw [P.read_derivative hy ha' he'] at hd'
    let v : H (n+1) := (Slice.blocks n 1).symm (0,fun _ => 1)
    have hnorm : normalCoord n v = 1 := by
      change (Slice.blocks n 1 ((Slice.blocks n 1).symm (0,fun _ => 1))).2 0 = 1
      rw [ContinuousLinearEquiv.apply_symm_apply]
    simpa [hnorm] using
        congrArg (fun l : H (n+1) →L[ℂ] ℂ => l v) hd'
  obtain ⟨b,hb,he'⟩ := P.divide_axis hj ha hv
  refine ⟨b,hb,?_⟩
  filter_upwards [he,he'] with x hx hx'
  rw [hx,hx',pow_two,mul_assoc]

/-- For a defining function with the prescribed first derivative the
difference from the initial equation lies in its square ideal. -/
theorem fixed_linear_term (hj : p ∈ U j) {u : X → ℂ} (hu : AX.Good u (i.val.base p))
    (hz : ∀ᶠ y in 𝓝 p, u (i.val.base y) = 0)
    (hd : ∀ᶠ y in 𝓝 p, fderiv ℂ (u ∘ (P.c j).symm) (P.z j y) =
      fderiv ℂ (P.w j ∘ (P.c j).symm) (P.z j y)) :
    ∃ a : X → ℂ, AX.Good a (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), u x - P.w j x = P.w j x ^ 2 * a x := by
  apply P.divide_two hj (g := fun x => u x - P.w j x)
  · apply (Atlas.good_iff (P.ambient j) (P.inside hj)).mpr
    exact ((Atlas.good_iff (P.ambient j) (P.inside hj)).mp hu).sub (P.variable_hol hj hj)
  · filter_upwards [hz,(U j).isOpen.eventually_mem hj] with y hy hy'
    exact sub_eq_zero.mpr (hy.trans (IdealSequence.zero y ((P.trace j y).mpr hy') (P.frame j)).symm)
  · have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
      i.val.base.hom.continuous.continuousAt
    filter_upwards [hd,(U j).isOpen.eventually_mem hj,ht.eventually hu.near] with y h hy ha
    have hb : AnalyticAt ℂ (u ∘ (P.c j).symm) (P.z j y) :=
      (Atlas.good_iff (P.ambient j) (P.inside hy)).mp ha
    have hw : AnalyticAt ℂ (P.w j ∘ (P.c j).symm) (P.z j y) := P.variable_hol hy hy
    exact (hb.differentiableAt.hasFDerivAt.sub hw.differentiableAt.hasFDerivAt).fderiv.trans
      (sub_eq_zero.mpr h)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.read_derivative
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.divide_two
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.fixed_linear_term
