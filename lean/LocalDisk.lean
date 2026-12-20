import DiskForms
import DiscExtension

/-! # Reading a pole and its smooth numerator on an open normal disk -/
namespace KT3.Normal
open ANNS.ScalarExteriorProduct Step2Flat SerreTube
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {r R : ℝ}

abbrev cylinder (X : Type) (R : ℝ) := (univ : Set X) ×ˢ Metric.ball (0 : ℂ) R

structure LocalDisk (X E : Type) [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (R : ℝ) where
  w : X → ℂ → ℂ
  vertical : X × ℂ → (ℂ →L[ℝ] E)
  h : X × ℂ → Fin (2*d) → E
  dw : X × ℂ → Form E 1
  u : X × ℂ → Form E (2*d)
  cv : ContinuousOn vertical (cylinder X R)
  ch : ContinuousOn h (cylinder X R)
  cd : ContinuousOn dw (cylinder X R)
  cu : ContinuousOn u (cylinder X R)
  zero : ∀ x, w x 0 = 0
  avoid : ∀ x z, z ≠ 0 → ‖z‖ < R → w x z ≠ 0
  derive : ∀ x z, ‖z‖ < R →
    HasFDerivAt (w x) ((oneToLinear (dw (x,z))).comp (vertical (x,z))) z
  first : X → ℂ
  ne : ∀ x, first x ≠ 0
  linear : ∀ x z, oneToLinear (dw (x,0)) (vertical (x,0) z) = first x * z
  tangent : ∀ x i, oneToLinear (dw (x,0)) (h (x,0) i) = 0

namespace LocalDisk
variable (D : LocalDisk X E d R)

structure Reading (D : LocalDisk X E d R) (r : ℝ) where
  C : Disc X
  F : DiskForms C E d
  size : C.R = r
  eqn : ∀ x z, ‖z‖ ≤ r → C.w x z = D.w x z
  vv : ∀ x z, ‖z‖ ≤ r → F.vertical (x,z) = D.vertical (x,z)
  hh : ∀ x z, ‖z‖ ≤ r → F.h (x,z) = D.h (x,z)
  dd : ∀ x z, ‖z‖ ≤ r → F.dw (x,z) = D.dw (x,z)
  uu : ∀ x z, ‖z‖ ≤ r → F.u (x,z) = D.u (x,z)

theorem reading (hr : 0 < r) (hlt : r < R) : Nonempty (Reading D r) := by
  let A (x : X) (z : ℂ) := (oneToLinear (D.dw (x,z))).comp (D.vertical (x,z))
  have dc : ContinuousOn (fun p => oneToLinear (D.dw p)) (cylinder X R) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
      (0 : Fin 1)).symm.continuous.comp_continuousOn D.cd
  have ac : ContinuousOn (uncurry A) (cylinder X R) := dc.clm_comp D.cv
  obtain ⟨C,hs,_,he⟩ := Disc.exists_extension_on D.w A D.first hr hlt D.zero D.derive
    ac D.ne D.linear D.avoid
  obtain ⟨f,hf,hm,hi⟩ := ANNS.SmoothBall.exists_cutoff (E := ℂ) hr hlt
  let k : X × ℂ → X × ℂ := fun p => (p.1,f p.2)
  have hk : Continuous k := continuous_fst.prodMk (hf.continuous.comp continuous_snd)
  have hkm : ∀ p, k p ∈ cylinder X R := fun p => ⟨trivial,mem_ball_zero_iff.mpr (hm p.2)⟩
  have hid (x : X) (z : ℂ) (hz : ‖z‖ ≤ r) : k (x,z) = (x,z) :=
    Prod.ext rfl (hi z hz).eq_of_nhds
  let F : DiskForms C E d := {
    vertical := D.vertical ∘ k
    h := D.h ∘ k
    dw := D.dw ∘ k
    u := D.u ∘ k
    cv := D.cv.comp_continuous hk hkm
    ch := D.ch.comp_continuous hk hkm
    cd := D.cd.comp_continuous hk hkm
    cu := D.cu.comp_continuous hk hkm
    normal := by
      intro x z hz b
      simp only [comp_apply,hid x z (hz.trans_eq hs),(he x z hz).2]
      rfl
    tangent := by
      intro x i
      simp only [comp_apply,hid x 0 (norm_zero.trans_le hr.le)]
      exact D.tangent x i }
  exact ⟨⟨C,F,hs,fun x z h => (he x z (h.trans_eq hs.symm)).1,
    fun x z h => congrArg D.vertical (hid x z h), fun x z h => congrArg D.h (hid x z h),
    fun x z h => congrArg D.dw (hid x z h), fun x z h => congrArg D.u (hid x z h)⟩⟩

end LocalDisk
end
end KT3.Normal
#print axioms KT3.Normal.LocalDisk.reading
