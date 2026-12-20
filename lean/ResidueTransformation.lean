import ResiduePatch
import PoleMatching

/-! # The residue transformation law for arbitrary choices of patches -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical nonZeroDivisors
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Coherence
open KT3.IdealSequence KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace KT3.ResidueStalks
noncomputable section

open ANNS.ChapterIII.ComplexTangent
open AnalyticGeometry.Adjunction ScalarRestriction VolumeFrame
open Descent.Frame Filter
open scoped Topology

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {i : A.object ⟶ AX.object} {bx : AX.Pure (d+1)} {by' : A.Pure d}

namespace Patch
variable (hi : ClosedEmbedding.Presentation i) (P Q : Patch i bx by')

abbrev weight : Y → ℂ :=
  Volume.density bx by' i.val.base P.p P.q (Atlas.extend (eqn P.a)) P.w

theorem domain {y : Y} (hy : i.val.base y ∈ P.U) : y ∈ (by'.coord P.p).source :=
  P.sourceY (show y ∈ pre i.val.toShHom P.U from hy)

include hi in
theorem good (y : Y) (hy : i.val.base y ∈ P.U) : A.Good P.weight y :=
  Volume.density_good bx by' (immersion hi).regular (P.domain hy) (P.sourceX hy)
    (Atlas.extend_good (eqn P.a) hy) (P.transverse y hy)

include hi in
theorem ne (y : Y) (hy : i.val.base y ∈ P.U) : P.weight y ≠ 0 :=
  Volume.density_ne bx by' (immersion hi) (P.domain hy) (P.sourceX hy)
    (Atlas.extend_good (eqn P.a) hy) (zero_eventually y hy P.a) (P.transverse y hy)

def factor : (Descent.R A.object.space.toRingedSpace (pre i.val.toShHom P.U))ˣ :=
  ((Atlas.isUnit_iff (Atlas.ofGood A (pre i.val.toShHom P.U) P.weight
    (fun y hy => P.good hi y hy))).mpr fun y => P.ne hi y.val y.property).unit

abbrev ambient : Descent.Frame (Tangent.omega bx (d+1)) P.U :=
  VolumeFrame.top bx (Iso.refl _) P.sourceX

abbrev tangential : Descent.Frame (canonical by') (pre i.val.toShHom P.U) :=
  VolumeFrame.top by' (canonicalIso by') P.sourceY

def along : Descent.Frame (canonical by') (pre i.val.toShHom P.U) :=
  scaled P.tangential (P.factor hi)

theorem along_change {T : Opens Y} (h : T ≤ pre i.val.toShHom P.U)
    (k : T ≤ pre i.val.toShHom Q.U) (y : T) :
    P.weight y * A.object.value y (coeff (P.along hi) (Q.along hi) h k) =
      Q.weight y * (ANNS.ChapterIII.Jacobian.hol
        ((by'.coord P.p).symm.trans (by'.coord Q.p)) (by'.coord P.p y)).det := by
  have hb := congrArg (A.object.value y)
    (balance P.tangential Q.tangential (P.factor hi) (Q.factor hi) h k)
  rw [map_mul,map_mul,top_change by' (canonicalIso by') P.sourceY Q.sourceY h k,
    Atlas.value (A := A) (W := T) (resR h (P.factor hi).val) y,
    Atlas.value (A := A) (W := T) (resR k (Q.factor hi).val) y] at hb
  exact hb

theorem law :
    scalar i.val.toShHom (P.U ⊓ Q.U) (coeff P.ambient Q.ambient inf_le_left inf_le_right) =
    scalar i.val.toShHom (P.U ⊓ Q.U) (coeff P.a Q.a inf_le_left inf_le_right) *
      coeff (P.along hi) (Q.along hi) (ScalarRestriction.mono i.val.toShHom inf_le_left)
        (ScalarRestriction.mono i.val.toShHom inf_le_right) := by
  let V := pre i.val.toShHom (P.U ⊓ Q.U)
  let u : AX.Ring (P.U ⊓ Q.U) := coeff P.a Q.a inf_le_left inf_le_right
  have extV (r s : A.Ring V) (he : ∀ y : V, A.object.value y r = A.object.value y s) : r = s :=
    Subtype.ext (funext fun y => (Atlas.value r y).symm.trans ((he y).trans (Atlas.value s y)))
  apply extV
  intro y
  have hp : i.val.base y.val ∈ P.U := y.property.1
  have hq : i.val.base y.val ∈ Q.U := y.property.2
  let x : ↥(P.U ⊓ Q.U) := ⟨i.val.base y.val,y.property⟩
  have hv (s : AX.Ring (P.U ⊓ Q.U)) : A.object.value y (scalar i.val.toShHom (P.U ⊓ Q.U) s)
      = AX.object.value x s := LocRingSpC.remark_3_95 i (V := P.U ⊓ Q.U) y s
  have hu : AX.object.value x u = Atlas.extend u (i.val.base y.val) :=
    (Atlas.value u x).trans (Atlas.extend_eq u x).symm
  have hc := Volume.density_change bx by' (immersion hi) (P.domain hp)
    (P.sourceX hp) (Q.domain hq) (Q.sourceX hq) (Atlas.extend_good (eqn P.a) hp)
    (Atlas.extend_good (eqn Q.a) hq) (Atlas.extend_good u x.property)
    (zero_eventually y.val hp P.a) (zero_eventually y.val hq Q.a) (op_eq P.a Q.a hp hq)
    (P.transverse y.val hp) (Q.transverse y.val hq)
  apply mul_right_cancel₀ (P.ne hi y.val hp)
  refine (congrArg (· * P.weight y.val) ((hv _).trans
    (top_change bx (Iso.refl _) P.sourceX Q.sourceX inf_le_left inf_le_right x))).trans
      (hc.trans ?_)
  symm
  rw [map_mul,mul_assoc,mul_comm _ (P.weight y.val)]
  exact congrArg₂ (· * ·) ((hv u).trans hu) (P.along_change hi Q
    (ScalarRestriction.mono i.val.toShHom inf_le_left)
    (ScalarRestriction.mono i.val.toShHom inf_le_right) y)

end Patch
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.Patch.ne
#print axioms KT3.ResidueStalks.Patch.good
#print axioms KT3.ResidueStalks.Patch.law
