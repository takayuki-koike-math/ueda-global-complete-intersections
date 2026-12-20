import TwistCoefficient
import TopSlotPull
import ANNS.ChapterIII.FormChangeMap

/-! # Pullback on sections from the image of a coordinate generator -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.DolbeaultExt
noncomputable section


open OrderedCech.Comparison.BaseMap TopSlot

theorem lead_value {n : ℕ} {D : Opens (H n)} {v : WithFrame.Local D}
    (hv : v ∈ degree D n 0) {z : H n} (hz : z ∈ D) :
    (lead v).val z = topCoeff n (Bidegree.evaluate D z v) := by
  have h := congrArg (Bidegree.evaluate D z) (factor_zero hv)
  rw [wedge_eval,scalar_eval,smul_mul_assoc,one_mul,TopSlot.dz,evaluate_basic,
    show (1 : Scalar D).val z = 1 from one_value hz,one_smul] at h
  rw [← h,map_smul,show topCoeff n (monomial (fullIndex n) (emptyIndex n)) = 1 from
    topCoeff_topWord n,smul_eq_mul,mul_one]

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n : ℕ}
    {M : Serre.Coefficients AX} {N : Serre.Coefficients A}
    {E : HolBundle.Object AX 1} {F : HolBundle.Object A 1}
    (b : AX.Pure m) (c : A.Pure n) (e : M ≅ E.sheaf) (u : N ≅ F.sheaf)
    {i : A.object ⟶ AX.object} (hf : A.Regular AX i.val.base)
    (P : Serre.twist b M ⟶ (Modules.direct i.val.toShHom).obj (Serre.twist c N))
    (a : (dualPresentation E).Display) (d : (dualPresentation F).Display)
    (h : d.base ≤ pre i.val.base a.base)

theorem coefficient_lead (s : sec (Serre.twist b M) a.base) {x : X} (hx : x ∈ a.base) :
    (lead ((encodeTwist b e a.base s).val ⟨a,le_rfl⟩ 0)).val (a.e x) =
      (coefficient b e a le_rfl s).val ⟨x,hx⟩ := by
  have he : m = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source hx))
  have ht : (encodeTwist b e a.base s).val ⟨a,le_rfl⟩ 0 ∈ degree a.domain a.dim 0 :=
    he ▸ Form.degree (encodeTwist b e a.base s) a le_rfl 0
  rw [lead_value ht (a.to_domain hx)]
  exact congrArg (topCoeff a.dim) (Form.point_eq (encodeTwist b e a.base s) a le_rfl hx 0).symm

theorem send_value (s : sec (Serre.twist b M) a.base)
    {y : Y} (hd : y ∈ d.base) (hy : y ∈ pre i.val.base a.base) :
    Form.point (encodeTwist c u (pre i.val.base a.base) (P.val.app (op a.base) s)) d y 0 =
      (coefficient b e a le_rfl s).val ⟨i.val.base y,hy⟩ •
        Form.point (encodeTwist c u (pre i.val.base a.base)
          (P.val.app (op a.base) (generator b e a))) d y 0 := by
  let g := coefficient b e a le_rfl s
  let k : A.Ring (pre i.val.base a.base) := i.val.c.app (op a.base) g
  have ek : k.val ⟨y,hy⟩ = g.val ⟨i.val.base y,hy⟩ :=
    (Atlas.value k ⟨y,hy⟩).symm.trans
      ((LocRingSpC.remark_3_95 i (V := a.base) ⟨y,hy⟩ g).trans
        (Atlas.value g ⟨i.val.base y,hy⟩))
  have es : s = g • generator b e a := by
    have e' := expand b e a le_rfl s
    rwa [Descent.Framing.resM_id] at e'
  let v : sec (Serre.twist c N) (pre i.val.base a.base) :=
    P.val.app (op a.base) (generator b e a)
  have ep : P.val.app (op a.base) s = k • v :=
    (congrArg (P.val.app (op a.base)) es).trans ((P.val.app (op a.base)).hom.map_smul g _)
  refine (congrArg (fun v : sec (Serre.twist c N) (pre i.val.base a.base) =>
    Form.point (encodeTwist c u _ v) d y 0) ep).trans ?_
  exact (encodeTwist_smul c u k v d hd hy 0).trans (congrArg (· • _) ek)

theorem send_section (s : sec (Serre.twist b M) a.base) :
    (encodeTwist c u (pre i.val.base a.base) (P.val.app (op a.base) s)).val ⟨d,h⟩ 0 =
      TopSlot.send (Display.along_substitution hf d a h)
        ((encodeTwist c u (pre i.val.base a.base)
          (P.val.app (op a.base) (generator b e a))).val ⟨d,h⟩ 0)
        0 ((encodeTwist b e a.base s).val ⟨a,le_rfl⟩ 0) := by
  let f := Display.along_substitution hf d a h
  apply Bidegree.evaluate_ext
  intro z hz
  let y := d.e.symm z
  have hd : y ∈ d.base := d.from_domain hz
  have hx : i.val.base y ∈ a.base := h hd
  have he : m = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source hx))
  have ht : (encodeTwist b e a.base s).val ⟨a,le_rfl⟩ 0 ∈ degree a.domain a.dim 0 :=
    he ▸ Form.degree (encodeTwist b e a.base s) a le_rfl 0
  have hv := send_value b c e u P a d s hd (h hd)
  rw [Form.point_eq _ d h hd,Form.point_eq _ d h hd,Display.atPoint,Display.atPoint] at hv
  have ey : d.e y = z := d.e.right_inv hz.1
  rw [ey] at hv
  rw [send_zero f _ ht,wedge_eval,scalar_eval,smul_mul_assoc,one_mul,f.scalarMap_apply _ hz]
  exact hv.trans (congrArg (· • _) (coefficient_lead b e a s hx).symm)

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.send_value
#print axioms KT3.DolbeaultExt.send_section