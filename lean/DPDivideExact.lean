import DPDivide

/-! # Characterization and uniqueness of the divided global sections -/

open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8400
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
open HolBundle AnalyticGeometry PointBlowup
open KT3.ResidueStalks.VolumeFrame (shrink)
variable {X : TopCat.{0}} {A : Atlas X} {n m : ℕ}

variable [T1Space X] {p : X} (c : Center A p n) (F : HolBundle.Object A 1)
    {U V : Opens X} {j k : Radial.Idx n} {x : c.space}
    (s : Fin m → Frame.sec F.sheaf ⊤)
    {f g : c.space → H m}

open Divide

/-- The product identity on every pair consisting of a downstairs frame and
an upstairs exceptional chart, including points of the exceptional divisor. -/
def Factorizes (t : Fin m → Frame.sec (corrected c F).sheaf ⊤) : Prop :=
  ∀ (U : Opens X) (a : Frame F.sheaf U) (j : Radial.Idx n) (z : c.space),
    c.proj z ∈ U → z ∈ Radial.U c j →
    components s a (c.proj z) =
      Radial.equation c j z • components t (Divide.basis c F a j) z

theorem factorizes_unique {t u : Fin m → Frame.sec (corrected c F).sheaf ⊤}
    (ht : Factorizes c F s t) (hu : Factorizes c F s u) : t = u := by
  funext l
  apply (corrected c F).data.predicate.ext
  intro y
  let z : c.space := y.val
  obtain ⟨i,hi⟩ := F.data.cover (c.proj z)
  obtain ⟨j,hj⟩ := Radial.cover c z
  let U := F.data.U i
  let a : Frame F.sheaf U := Divide.native F i
  let W := domain c U j
  let b := Divide.basis c F a j
  have hz : z ∈ W := ⟨hi,hj⟩
  have H := W.isOpen.eventually_mem hz
  have e : components t b z = components u b z := by
    have : (𝓝[c.divisorᶜ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (c.dense z)
    refine tendsto_nhds_unique_of_eventuallyEq
      ((components_good t b hz).continuousAt.tendsto.mono_left
        (show 𝓝[c.divisorᶜ] z ≤ 𝓝 z from nhdsWithin_le_nhds))
      ((components_good u b hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds H] with w hw h
    have ne := ne_of_eq_of_ne (Radial.eq_off c j hw).symm (Radial.nonzero c j h.2)
    exact smul_right_injective _ ne ((ht U a j w h.1 h.2).symm.trans (hu U a j w h.1 h.2))
  have he := congrFun e l
  let v : W := ⟨z,hz⟩
  have hv := (components_val t b le_rfl v l).symm.trans
    (he.trans (components_val u b le_rfl v l))
  have e1 := CLPT.BundleFrame.span (corrected c F) b le_rfl (resM le_top (t l)) v
  have e2 := CLPT.BundleFrame.span (corrected c F) b le_rfl (resM le_top (u l)) v
  exact e1.trans ((congrArg (· • CLPT.BundleFrame.atPoint (corrected c F) b hz) hv).trans e2.symm)

theorem divide_exact (h : ∀ z : c.space, ∃ U : Opens X, ∃ a : Frame F.sheaf U, ∃ j : Radial.Idx n,
      c.proj z ∈ U ∧ z ∈ Radial.U c j ∧ ∃ f : c.space → H m, c.atlas.Good f z ∧
      ∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • f y) :
    ∃! t : Fin m → Frame.sec (corrected c F).sheaf ⊤, Factorizes c F s t := by
  obtain ⟨t,ht⟩ := divide_coefficients c F s h
  suffices h' : Factorizes c F s t from ⟨t,h',fun u hu => factorizes_unique c F s hu h'⟩
  intro U a j z ha hj
  obtain ⟨V,b,k,hb,hk,g,hg,eg⟩ := h z
  rw [components_change s a b ha hb,eg.self_of_nhds,
    components_change t (Divide.basis c F a j) (Divide.basis c F b k)
      (show z ∈ domain c U j from ⟨ha,hj⟩) (show z ∈ domain c V k from ⟨hb,hk⟩),
    (ht z V b k g hb hk hg eg).eq_of_nhds,basis_ratio c F a b ha hb hj hk,
    equation_ratio c hj hk,smul_smul,smul_smul,mul_comm (Radial.equation c j z),mul_assoc]

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.factorizes_unique
#print axioms KT3.CI.DP.Blow.divide_exact
