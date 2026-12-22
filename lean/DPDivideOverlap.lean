import DPDivideFrame

/-! # Cancellation on the complement of the exceptional divisor and extension by density -/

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

namespace Divide

variable [T1Space X] {p : X} (c : Center A p n) (F : HolBundle.Object A 1)
    {U V : Opens X} {j k : Radial.Idx n} {x : c.space}
    (s : Fin m → Frame.sec F.sheaf ⊤)
    {f g : c.space → H m}

theorem cancel (a : Frame F.sheaf U) (b : Frame F.sheaf V)
    (ha : c.proj x ∈ U) (hb : c.proj x ∈ V)
    (hj : x ∈ Radial.U c j) (hk : x ∈ Radial.U c k)
    (hf : components s a (c.proj x) = Radial.equation c j x • f x)
    (hg : components s b (c.proj x) = Radial.equation c k x • g x)
    (hx : x ∉ c.divisor) :
    f x = ratio (basis c F a j) (basis c F b k) x • g x := by
  have ne : Radial.equation c j x ≠ 0 :=
    ne_of_eq_of_ne (Radial.eq_off c j hx).symm (Radial.nonzero c j hj)
  have h := components_change s a b ha hb
  rw [hf,hg,equation_ratio c hj hk] at h
  rw [basis_ratio c F a b ha hb hj hk]
  apply smul_right_injective _ ne
  dsimp only
  rw [h,smul_smul,smul_smul,mul_comm (Radial.equation c j x),mul_assoc]

theorem compatible (a : Frame F.sheaf U) (b : Frame F.sheaf V)
    (ha : c.proj x ∈ U) (hb : c.proj x ∈ V)
    (hj : x ∈ Radial.U c j) (hk : x ∈ Radial.U c k)
    (hf : c.atlas.Good f x) (hg : c.atlas.Good g x)
    (ef : ∀ᶠ z in 𝓝 x, components s a (c.proj z) = Radial.equation c j z • f z)
    (eg : ∀ᶠ z in 𝓝 x, components s b (c.proj z) = Radial.equation c k z • g z) :
    f x = ratio (basis c F a j) (basis c F b k) x • g x := by
  let W := domain c U j ⊓ domain c V k
  have hx : x ∈ W := ⟨⟨ha,hj⟩,hb,hk⟩
  have hr : c.atlas.Good (ratio (basis c F a j) (basis c F b k)) x :=
    Atlas.extend_good (A:=c.atlas) (W:=W) _ hx
  have : (𝓝[c.divisorᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (c.dense x)
  refine tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left (show 𝓝[c.divisorᶜ] x ≤ 𝓝 x from nhdsWithin_le_nhds))
    ((hr.continuousAt.smul hg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds ef,mem_nhdsWithin_of_mem_nhds eg] with z hz hw h1 h2
  exact cancel c F s a b hw.1.1 hw.2.1 hw.1.2 hw.2.2 h1 h2 hz

end Divide
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Divide.cancel
#print axioms KT3.CI.DP.Blow.Divide.compatible
