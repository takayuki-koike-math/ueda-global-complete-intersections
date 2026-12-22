import CINormalDimension
import DPDivideFrame
import ANNS.ChapterIII.AdjunctionOnto

/-! # The differential of the defining tuple on its common zero set

The operator is independent of the chosen line frame and tangent chart.
On overlaps the derivative of the transition multiplies the zero section. -/
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.ComplexTangent
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Normal
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {N n r : ℕ}
    {M : Modules.Mod AX.object.space.toRingedSpace} {s : Fin r → Frame.sec M ⊤}
    {bx : AX.Pure N} {L : HolBundle.Object AX 1}

open AnalyticGeometry.Adjunction Atlas
open CLPT.BundleFrame

private theorem at_frame_of_dim (hd : N = n+r) (tr : Transverse i bx s)
    (y : Y) {U : Opens X} (a : Frame M U) (ha : i.val.base y ∈ U) :
    components s a (i.val.base y) = 0 ∧
      Surjective (fderiv ℂ (components s a ∘ (bx.coord (i.val.base y)).symm)
        (bx.coord (i.val.base y) (i.val.base y))) := by
  subst N
  exact (show IsTransverse i bx s from tr).at_frame y a ha

theorem Transverse.at_frame (tr : Transverse i bx s)
    (y : Y) {U : Opens X} (a : Frame M U) (ha : i.val.base y ∈ U) :
    components s a (i.val.base y) = 0 ∧
      Surjective (fderiv ℂ (components s a ∘ (bx.coord (i.val.base y)).symm)
        (bx.coord (i.val.base y) (i.val.base y))) := by
  obtain ⟨_,b,_,_,hs⟩ := tr y
  have h := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℂ (components s b ∘ (bx.coord (i.val.base y)).symm)
      (bx.coord (i.val.base y) (i.val.base y))).toLinearMap) hs
  have hr : r ≤ N := by simpa [H] using h
  exact at_frame_of_dim (Nat.sub_add_cancel hr).symm tr y a ha

variable (e : M ≅ L.sheaf)

def frame (j : L.data.I) : Frame M (L.data.U j) :=
  move e (DP.Blow.Divide.native L j)

theorem frame_change {x : X} {j l : L.data.I} (hj : x ∈ L.data.U j) (hl : x ∈ L.data.U l) :
    ratio (frame e j) (frame e l) x = factor L j l x := by
  let z : ↥(L.data.U j ⊓ L.data.U l) := ⟨x,hj,hl⟩
  refine Eq.trans ?_ (DP.Blow.Divide.native_ratio L j l hj hl)
  unfold frame
  rw [ratio_val _ _ z,ratio_val (DP.Blow.Divide.native L j) _ z,move_coeff]

def entry (s : Fin r → Frame.sec M ⊤) (j : L.data.I) (k : Fin r) (x : X) : ℂ :=
  components s (frame e j) x k

theorem entry_good {j : L.data.I} {x : X} (hj : x ∈ L.data.U j) (k : Fin r) :
    AX.Good (entry e s j k) x := good_pi.mp (components_good s (frame e j) hj) k

theorem grad_entry {j : L.data.I} {x : X} (hj : x ∈ L.data.U j)
    (k : Fin r) (v : H N) :
    grad bx x (entry e s j k) x v =
      fderiv ℂ (components s (frame e j) ∘ (bx.coord x).symm) (bx.coord x x) v k := by
  let c := bx.coord x
  have hF : AnalyticAt ℂ (components s (frame e j) ∘ c.symm) (c x) :=
    (Atlas.good_iff (bx.admitted x) (bx.mem x)).mp (components_good _ _ hj)
  have h := (ContinuousLinearMap.proj k : H r →L[ℂ] ℂ).hasFDerivAt.comp
    (c x) hF.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun h.fderiv v

def differential (i : A.object ⟶ AX.object) (bx : AX.Pure N) (s : Fin r → Frame.sec M ⊤)
    (y : Y) : (TA bx).V (i.val.base y) →ₗ[ℂ] (Fin r → L.V (i.val.base y)) :=
  let x := i.val.base y
  let j := (L.data.cover x).choose
  LinearMap.pi fun k => ((grad bx x (entry e s j k) x).toLinearMap.comp
    ((TA bx).data.read x x)).smulRight (L.data.write j x (Pi.single 0 1))

theorem differential_read (tr : Transverse i bx s) (y : Y) (t : X) {j : L.data.I}
    (hj : i.val.base y ∈ L.data.U j) (ht : i.val.base y ∈ (bx.coord t).source)
    (v : (TA bx).V (i.val.base y)) (k : Fin r) :
    L.data.read j (i.val.base y) (differential e i bx s y v k) 0 =
      grad bx t (entry e s j k) (i.val.base y) ((TA bx).data.read t (i.val.base y) v) := by
  let x : X := i.val.base y
  let l := (L.data.cover x).choose
  have hl : x ∈ L.data.U l := (L.data.cover x).choose_spec
  have he : entry e s j k =ᶠ[𝓝 x] factor L j l * entry e s l k := by
    filter_upwards [(L.data.U j).isOpen.eventually_mem hj,
      (L.data.U l).isOpen.eventually_mem hl] with z hj' hl'
    have hc := components_change s (frame e j) (frame e l) hj' hl'
    rw [frame_change e hj' hl'] at hc
    exact congrFun hc k
  have h0 : entry e s l k x = 0 := congrFun (tr.at_frame y (frame e l) hl).1 k
  have hg := entry_good (s := s) e hl k
  change L.data.read j x (grad bx x (entry e s l k) x ((TA bx).data.read x x v) •
    L.data.write l x (Pi.single 0 1)) 0 = _
  rw [grad_product bx hg (factor_good L hj hl) h0 he ht,smul_apply,smul_eq_mul,
    grad_change bx hg ht (bx.mem x),change_read bx ht (bx.mem x),map_smul,Pi.smul_apply,
    smul_eq_mul,mul_comm,factor_basis L hj hl]

end
end KT3.CI.Normal
#print axioms KT3.CI.Normal.Transverse.at_frame
#print axioms KT3.CI.Normal.grad_entry
#print axioms KT3.CI.Normal.differential_read
