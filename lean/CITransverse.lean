import CILine
import CIProduct

/-! # Transversality of global sections in arbitrary holomorphic line frames

The transversality witness can be chosen independently at each point.
The change of frame multiplies the differential by a nonzero scalar on
the common zero locus, even when neither frame is flat.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI
open CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r : ℕ} {p : Y} {T : Opens X} {w : X → H r}

open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace} {U V W : Opens X}
    {x : X}

def components (s : Fin r → Frame.sec M ⊤) (a : Frame M U) (x : X) (l : Fin r) : ℂ :=
  Atlas.extend (A := AX) (W := U) (val a le_rfl (resM le_top (s l))) x

def ratio (a : Frame M U) (b : Frame M V) (x : X) : ℂ :=
  Atlas.extend (A := AX) (W := U ⊓ V) (coeff a b inf_le_left inf_le_right) x

variable (s : Fin r → Frame.sec M ⊤) (a : Frame M U) (b : Frame M V)

theorem components_good (ha : x ∈ U) : AX.Good (components s a) x := by
  apply (analyticAt_pi_iff (f := fun l z => components s a ((AX.chart x).e.symm z) l)).mpr
  intro l
  exact Atlas.extend_good (A := AX) (W := U) (val a le_rfl (resM le_top (s l))) ha

theorem components_val (ha : W ≤ U) (z : W) (l : Fin r) :
    components s a z.val l = AX.object.value z (val a ha (resM le_top (s l))) := by
  let u : U := ⟨z.val,ha z.property⟩
  let v : AX.Ring U := val a le_rfl (resM le_top (s l))
  have e := val_res a le_rfl ha (resM le_top (s l))
  rw [Descent.res_comp] at e
  exact (Atlas.extend_eq v u).trans ((Atlas.value (A := AX) (W := U) v u).symm.trans
    (((AX.object.value_res ha v z).symm).trans (congrArg (AX.object.value z) e.symm)))

theorem ratio_val (z : ↥(U ⊓ V)) :
    ratio a b z.val = AX.object.value z (coeff a b inf_le_left inf_le_right) := by
  let v : AX.Ring (U ⊓ V) := coeff a b inf_le_left inf_le_right
  exact (Atlas.extend_eq v z).trans ((Atlas.value (A := AX) (W := U ⊓ V) v z).symm)

theorem ratio_ne (ha : x ∈ U) (hb : x ∈ V) : ratio a b x ≠ 0 := by
  let v : ↥(U ⊓ V) := ⟨x,ha,hb⟩
  refine ne_of_eq_of_ne (ratio_val a b v) ?_
  exact ((Descent.Frame.trans a b inf_le_left inf_le_right).isUnit.map
    (AX.object.value (U := U ⊓ V) v)).ne_zero

theorem components_change (ha : x ∈ U) (hb : x ∈ V) :
    components s a x = ratio a b x • components s b x := by
  let v : ↥(U ⊓ V) := ⟨x,ha,hb⟩
  funext l
  change components s a v.val l = ratio a b v.val * components s b v.val l
  rw [ratio_val a b v,components_val s a inf_le_left v l,components_val s b inf_le_right v l,
    ← map_mul]
  congr 1
  rw [coeff,mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,vec_val]

theorem components_derivative (bx : AX.Pure (n+r)) (ha : x ∈ U) (hb : x ∈ V)
    (hz : components s b x = 0) :
    fderiv ℂ (components s a ∘ (bx.coord x).symm) (bx.coord x x) =
      ratio a b x • fderiv ℂ (components s b ∘ (bx.coord x).symm) (bx.coord x x) := by
  let c := bx.coord x
  have hx : x ∈ c.source := bx.mem x
  have hr : AX.Good (ratio a b) x :=
    Atlas.extend_good (A := AX) (W := U ⊓ V) _ ⟨ha,hb⟩
  have hc : AnalyticAt ℂ (ratio a b ∘ c.symm) (c x) :=
    (Atlas.good_iff (bx.admitted x) hx).mp hr
  have hs : AnalyticAt ℂ (components s b ∘ c.symm) (c x) :=
    (Atlas.good_iff (bx.admitted x) hx).mp (components_good s b hb)
  have he : (components s a ∘ c.symm) =ᶠ[𝓝 (c x)]
      ((ratio a b ∘ c.symm) • (components s b ∘ c.symm)) := by
    filter_upwards [(c.tendsto_symm hx).eventually
      ((U ⊓ V).isOpen.eventually_mem (show x ∈ U ⊓ V from ⟨ha,hb⟩))] with z h
    exact components_change s a b h.1 h.2
  have hd := hc.differentiableAt.hasFDerivAt.smul hs.differentiableAt.hasFDerivAt
  change fderiv ℂ (components s a ∘ c.symm) (c x) = _
  rw [he.fderiv_eq,hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change (ratio a b (c.symm (c x))) • fderiv ℂ (components s b ∘ c.symm) (c x) v +
    fderiv ℂ (ratio a b ∘ c.symm) (c x) v • components s b (c.symm (c x)) = _
  rw [c.left_inv hx,hz,smul_zero,add_zero]
  rfl

theorem components_surj (bx : AX.Pure (n+r)) (ha : x ∈ U) (hb : x ∈ V)
    (hz : components s b x = 0)
    (hd : Function.Surjective (fderiv ℂ (components s b ∘ (bx.coord x).symm) (bx.coord x x))) :
    Function.Surjective (fderiv ℂ (components s a ∘ (bx.coord x).symm) (bx.coord x x)) := by
  rw [components_derivative s a b bx ha hb hz]
  intro y
  obtain ⟨v,hv⟩ := hd ((ratio a b x)⁻¹ • y)
  exact ⟨v,by rw [smul_apply,hv,smul_inv_smul₀ (ratio_ne a b ha hb)]⟩

/-- Each point admits a frame in which the sections vanish there
and their differential maps onto the full normal coordinate space. -/
def IsTransverse (i : A.object ⟶ AX.object) (bx : AX.Pure (n+r))
    {M : Modules.Mod AX.object.space.toRingedSpace} (s : Fin r → Frame.sec M ⊤) : Prop :=
  ∀ p : Y, ∃ (W : Opens X) (b : Frame M W), i.val.base p ∈ W ∧
    components s b (i.val.base p) = 0 ∧
      Function.Surjective (fderiv ℂ (components s b ∘ (bx.coord (i.val.base p)).symm)
        (bx.coord (i.val.base p) (i.val.base p)))

variable {bx : AX.Pure (n+r)}

theorem IsTransverse.at_frame {s : Fin r → Frame.sec M ⊤} (h : IsTransverse i bx s)
    (p : Y) (a : Frame M U) (ha : i.val.base p ∈ U) :
    components s a (i.val.base p) = 0 ∧
      Function.Surjective (fderiv ℂ (components s a ∘ (bx.coord (i.val.base p)).symm)
        (bx.coord (i.val.base p) (i.val.base p))) := by
  obtain ⟨_,b,hb,hz,hd⟩ := h p
  exact ⟨by rw [components_change s a b ha hb,hz,smul_zero],
    components_surj s a b bx ha hb hz hd⟩

namespace LineAtlas
variable (D : LineAtlas i r)

abbrev Transverse (bx : AX.Pure (n+r)) : Prop := IsTransverse i bx D.s

theorem surj (h : D.Transverse bx) (p : Y) :
    Function.Surjective (fderiv ℂ (D.w p ∘ (bx.coord (i.val.base p)).symm)
      (bx.coord (i.val.base p) (i.val.base p))) :=
  (h.at_frame p (D.frame p) (D.center p)).2

theorem zero_at (h : D.Transverse bx) {a p : Y} (ha : i.val.base p ∈ D.G a) :
    D.w a (i.val.base p) = 0 :=
  (h.at_frame p (D.frame a) ha).1

theorem zeros (h : D.Transverse bx) (p : Y) : ∀ᶠ y in 𝓝 p, D.w p (i.val.base y) = 0 := by
  filter_upwards [i.val.base.hom.continuous.continuousAt.eventually
    ((D.G p).isOpen.eventually_mem (D.center p))] with y hy
  exact D.zero_at h hy

end LineAtlas

end KT3.CI
end
#print axioms KT3.CI.components_good
#print axioms KT3.CI.components_val
#print axioms KT3.CI.ratio_val
#print axioms KT3.CI.ratio_ne
#print axioms KT3.CI.components_change
#print axioms KT3.CI.components_derivative
#print axioms KT3.CI.components_surj
#print axioms KT3.CI.IsTransverse.at_frame
#print axioms KT3.CI.LineAtlas.surj
#print axioms KT3.CI.LineAtlas.zero_at
#print axioms KT3.CI.LineAtlas.zeros
