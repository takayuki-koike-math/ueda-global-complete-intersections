import DPStrictGeometry

/-! # §2.2. Simple intersection of the curve with the exceptional divisor

On the lifted curve the radial variable itself is a holomorphic local
parameter, so the contribution of the exceptional divisor is one point. -/
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X} {r m : ℕ}

variable [T1Space X] (c : Center A p r)
    (e f : ProjectiveAtlas.Frame (H (r+1)) r)
    {w : X → H r} {z : c.space}

theorem change_exceptional (hf : z ∈ (patch c f).source) :
    exceptionalEq c e z = changeFactor c e f z * exceptionalEq c f z := by
  change lead e (c.e (c.proj z)) = _
  rw [radial c f hf,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem change_mul (g : ProjectiveAtlas.Frame (H (r+1)) r)
    (hf : z ∈ (patch c f).source) :
    changeFactor c e f z * changeFactor c f g z = changeFactor c e g z := by
  change _ = lead e (normalized (lead g) (c.direction z))
  rw [normalized_change c f g hf,map_smul,smul_eq_mul,mul_comm]
  rfl

variable {S : Set X}

theorem simple (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0)
    (g : IsSubmanifold c.atlas (transform c S))
    (q : transform c S) (hq : c.proj q.val = p) :
    let t := fun y : transform c S => fun _ : Fin 1 => exceptionalEq c e y.val
    t q = 0 ∧ g.atlas.Good t q ∧
      ∃ u : H 1 → transform c S, u 0 = q ∧ (plain 1).RegularAt g.atlas u 0 ∧
        t ∘ u =ᶠ[𝓝 0] id ∧ u ∘ t =ᶠ[𝓝 q] id := by
  intro t
  let a := patch c e
  have hq' : q.val ∈ a.source :=
    on_axis c e hw hS (c.in_inner.mpr (hq.symm ▸ c.mem)) q.property
  have hz : t q = 0 := funext fun _ => (exceptional_iff c e hq').mpr hq
  have he (y : transform c S) (hy : y.val ∈ a.source) :
      a y.val = (Slice.blocks r 1).symm (0,t y) := by
    have h0 : ratios e (c.direction y.val) = 0 :=
      (curve_iff c e e hw hy hS).mp y.property
    rw [show a y.val = _ from coordinates c e y.val,h0]
  let v := fun s : H 1 => (Slice.blocks r 1).symm (0,s)
  have hv : v 0 = a q.val := by rw [he q hq',hz]
  let P := fun s : H 1 => a.symm (v s)
  have hp (s : H 1) (hs : v s ∈ a.target) : P s ∈ transform c S := by
    apply (curve_iff c e e hw (a.map_target hs) hS).mpr
    rw [residual_coord,show patch c e (a.symm (v s)) = v s from a.right_inv hs]
    exact congrArg Prod.fst ((Slice.blocks r 1).apply_symm_apply _)
  let u : H 1 → transform c S :=
    fun s => if h : v s ∈ a.target then ⟨P s,hp s h⟩ else q
  have hu (s : H 1) (hs : v s ∈ a.target) : (u s).val = a.symm (v s) := by
    simp [u,hs,P]
  have h0 : v 0 ∈ a.target := hv.symm ▸ a.map_source hq'
  have ha : AnalyticAt ℂ v 0 :=
    ((Slice.blocks r 1).symm.analyticAt _).comp (f := fun s => (0,s))
      (analyticAt_const.prod analyticAt_id)
  have hn := ha.continuousAt.eventually (a.open_target.eventually_mem h0)
  refine ⟨hz,good_pi.mpr (fun _ => (good_exceptional c e hq').comp (g.inclusion q)),u,
    Subtype.ext ((hu 0 h0).trans (by rw [hv,a.left_inv hq'])),?_,?_,?_⟩
  · apply (g.regularAt_iff u 0).mpr
    have hr : (plain 1).RegularAt (plain (r+1)) v 0 := regular_plain.mpr (plain_iff.mpr ha)
    apply ((inverse_regular (admitted_patch c e) h0).comp (F := v) hr).congr
    exact hn.mono fun s hs => (hu s hs).symm
  · filter_upwards [hn] with s hs
    funext j
    have h : (u s).val ∈ a.source := by rw [hu s hs]; exact a.map_target hs
    have h' : a (u s).val = v s := by rw [hu s hs,a.right_inv hs]
    exact congrFun (congrArg Prod.snd ((Slice.blocks r 1).symm.injective
      ((he (u s) h).symm.trans h'))) j
  filter_upwards [(g.inclusion q).1.eventually (a.open_source.eventually_mem hq')] with y hy
  have hv' : v (t y) = a y.val := (he y hy).symm
  apply Subtype.ext
  exact (hu _ (hv'.symm ▸ a.map_source hy)).trans (by rw [hv',a.left_inv hy]; rfl)

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.change_exceptional
#print axioms KT3.CI.DP.Strict.change_mul
#print axioms KT3.CI.DP.Strict.simple
