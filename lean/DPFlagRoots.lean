import DPFlagPower

/-! # §5. Local roots of the lifted section and infinite type -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open Filter
open scoped Topology
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {L : HolBundle.Object AX 1} {i : A.object ⟶ AX.object}
    {x : X} {r d : ℕ}

/-- A local frame of L whose d-th power is the given section. -/
theorem root_frame (hd : 0 < d) (t : sec (Line.power L d).sheaf ⊤)
    (hn : ev (Line.power L d) t x ≠ 0) :
    ∃ (W : Opens X) (b : Frame L.sheaf W), x ∈ W ∧ ∀ z ∈ W,
      components (fun _ : Fin 1 => t) (powerFrame b d) z 0 = 1 := by
  obtain ⟨U,hx,⟨e⟩⟩ := slice_frame L.rank x
  let s := fun _ : Fin 1 => t
  let f := fun z => components s (powerFrame e d) z 0
  have hf (z : X) (hz : z ∈ U) : AX.Good f z :=
    Atlas.extend_good (A := AX) (W := U)
      (val (powerFrame e d) le_rfl (resM le_top t)) hz
  obtain ⟨W,l,hw,sub,hl⟩ := local_power_root hd hx hf ((ev_ne t (powerFrame e d) hx).mp hn)
  obtain ⟨b,hb⟩ := frame_of_unit e sub (l := l)
    (fun z hz => (hl z hz).1) (fun z hz => (hl z hz).2.1)
  refine ⟨W,b,hw,fun z hz => ?_⟩
  have he := congrFun (components_change s (powerFrame e d) (powerFrame b d) (sub hz) hz) 0
  rw [Pi.smul_apply,smul_eq_mul,power_ratio e b (sub hz) hz,hb z hz] at he
  apply mul_left_cancel₀ (pow_ne_zero d (hl z hz).2.1)
  exact he.symm.trans ((hl z hz).2.2.symm.trans (mul_one _).symm)

/-- The transition factors are d-th roots of unity on the whole overlap. -/
def RootFrames (i : A.object ⟶ AX.object) (L : HolBundle.Object AX 1) (d : ℕ) : Prop :=
  ∃ (G : Y → Opens X) (e : ∀ p, Frame L.sheaf (G p)),
    (∀ p, i.val.base p ∈ G p) ∧
      ∀ p q (z : X), z ∈ G p → z ∈ G q → ratio (e p) (e q) z ^ d = 1

theorem roots (hd : 0 < d) (t : sec (Line.power L d).sheaf ⊤)
    (hn : ∀ p : Y, ev (Line.power L d) t (i.val.base p) ≠ 0) :
    RootFrames i L d := by
  choose G e hg he using fun p => root_frame hd t (hn p)
  refine ⟨G,e,hg,fun p q z hp hq => ?_⟩
  have h := congrFun (components_change (fun _ : Fin 1 => t)
    (powerFrame (e p) d) (powerFrame (e q) d) hp hq) 0
  rw [Pi.smul_apply,smul_eq_mul,power_ratio (e p) (e q) hp hq,
    he p z hp,he q z hq,mul_one] at h
  exact h.symm

theorem RootFrames.flat (h : RootFrames i L d) (hd : 0 < d) : FlatNear i L.sheaf := by
  obtain ⟨G,e,hg,he⟩ := h
  refine ⟨G,e,hg,fun p q z hp hq => ?_⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp
  rw [← norm_pow,he p q z hp hq,norm_one,one_pow]

/-- If the original defining sections vanish on Y, their components in
    parallel frames already satisfy all the finite order conditions. -/
theorem infinite (h : FlatNear i L.sheaf) (s : Fin r → sec L.sheaf ⊤)
    (hz : ∀ p : Y, ∀ j, ev L (s j) (i.val.base p) = 0) : InfiniteType i s := by
  obtain ⟨G,e,hg,he⟩ := h
  let U := fun p => (Opens.map i.val.base).obj (G p)
  have hc : iSup U = ⊤ := top_unique fun p _ => Opens.mem_iSup.mpr ⟨p,hg p⟩
  let B : Frames i L.sheaf U := ⟨G,e,fun _ _ hy => hy,fun p q y => he p q _⟩
  intro m _
  refine ⟨Y,U,hc,B,fun p => components s (e p),?_,?_⟩
  · intro p y hy
    refine ⟨components_good s (e p) hy,?_,rfl⟩
    funext j
    exact not_ne_iff.mp (mt (ev_ne (s j) (e p) hy).mpr (not_ne_iff.mpr (hz y j)))
  intro p q y hp hq j
  let z := i.val.base y
  let W := G p ⊓ G q
  have hw : z ∈ W := ⟨hp,hq⟩
  have hc' : ∀ᶠ t in 𝓝 z, ratio (e p) (e q) t = ratio (e p) (e q) z := by
    apply Presentation.Dolbeault.ScalarForms.Smooth.Flatness.near_constant
    · exact Atlas.extend_good (A := AX) (W := W) _ hw
    filter_upwards [W.isOpen.eventually_mem hw] with t ht
    exact he p q t ht.1 ht.2
  refine ⟨W,hw,0,?_,by rw [map_zero]; exact Ideal.zero_mem _⟩
  filter_upwards [W.isOpen.eventually_mem hw,hc'] with t ht het
  change ratio (e p) (e q) z * components s (e q) t j - components s (e p) t j =
    Atlas.extend (A := AX) (W := W) 0 t
  rw [components_change s (e p) (e q) ht.1 ht.2,Pi.smul_apply,smul_eq_mul,het,sub_self]
  exact ((Atlas.extend_eq (A := AX) (W := W) 0 ⟨t,ht⟩).trans
    ((Atlas.value (A := AX) (W := W) 0 ⟨t,ht⟩).symm.trans (map_zero _))).symm

end
end KT3.CI.DP

#print axioms KT3.CI.DP.root_frame
#print axioms KT3.CI.DP.roots
#print axioms KT3.CI.DP.RootFrames.flat
#print axioms KT3.CI.DP.infinite
