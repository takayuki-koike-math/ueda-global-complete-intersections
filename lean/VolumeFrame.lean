import ResidueAtlasIso
import CanonicalUntwist
import ANNS.ChapterIII.CanonicalSheaf
import ANNS.ChapterIII.NowhereZeroUnits

/-! # Local volume frames and their rescaling by a nowhere vanishing function -/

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

open Descent.Frame
open Descent (R)
namespace VolumeFrame
section Ring
open AlgebraicGeometry
variable {X : RingedSpace.{0}} {M : Modules.Mod X} {U V T D : Opens X}

def shrink (a : Descent.Frame M U) (h : V ≤ U) : Descent.Frame M V := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W ↦
      (Descent.Framing.coord a (W.unop.hom.le.trans h)).toModuleIso) ?_)
  intro B C f
  ext x
  exact val_res a (B.unop.hom.le.trans h) f.unop.left.le x

def dilate (s : (R X U)ˣ) (h : T ≤ U) : R X T ≃ₗ[R X T] R X T where
  toFun a := resR h (s⁻¹).val * a
  invFun a := resR h s.val * a
  map_add' a b := mul_add _ _ _
  map_smul' r a := mul_left_comm _ _ _
  left_inv a := by dsimp only; rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul]
  right_inv a := by dsimp only; rw [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

def scaled (a : Descent.Frame M U) (s : (R X U)ˣ) : Descent.Frame M U := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W ↦
      ((Descent.Framing.coord a W.unop.hom.le).trans (dilate s W.unop.hom.le)).toModuleIso) ?_)
  intro B C f
  ext x
  let h := B.unop.hom.le
  let k := f.unop.left.le
  change resR (k.trans h) (s⁻¹).val * val a (k.trans h) (resM k x) =
    resR k (resR h (s⁻¹).val * val a h x)
  rw [map_mul,Descent.Atlas.compR,val_res]

theorem balance (a : Descent.Frame M U) (b : Descent.Frame M V) (s : (R X U)ˣ)
    (t : (R X V)ˣ) (h : T ≤ U) (k : T ≤ V) :
    resR h s.val * coeff (scaled a s) (scaled b t) h k =
      resR k t.val * coeff a b h k := by
  change resR h s.val * (resR h (s⁻¹).val * val a h (vec b k (resR k t.val * 1))) = _
  rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul,Descent.Framing.val_change a b h k,
    val_vec,mul_one,mul_comm]

end Ring

variable {Z : Type} [TopologicalSpace Z] {B : Atlas Z} {n : ℕ}
    (b : B.Pure n) {M : Serre.Coefficients B} (e : M ≅ Tangent.omega b n)
    {U V T : Opens Z} {p q : Z}

def top (h : U ≤ Tangent.window b p) : Descent.Frame M U :=
  shrink ((((Tangent.canonical b).data.frames.e p).transport
    (e ≪≫ (Tangent.canonicalIso b).symm)).lineFrame) h

theorem top_change (hp : U ≤ Tangent.window b p) (hq : V ≤ Tangent.window b q)
    (h : T ≤ U) (k : T ≤ V) (x : T) :
    B.object.value x (coeff (top b e hp) (top b e hq) h k) =
      (ANNS.ChapterIII.Jacobian.hol ((b.coord p).symm.trans (b.coord q)) (b.coord p x)).det := by
  let t := (Tangent.canonical b).data.frames
  let l := e ≪≫ (Tangent.canonicalIso b).symm
  change B.object.value x (coeff ((t.e p).transport l).lineFrame
    ((t.e q).transport l).lineFrame (h.trans hp) (k.trans hq)) = _
  rw [RankDescent.Triv.line_change,RankDescent.Triv.transport_change,
    ← RankDescent.Triv.line_change]
  rw [Atlas.value (A := B) (W := T)]
  refine Eq.trans ?_ (Tangent.canonical_cech b p q (h.trans hp) (k.trans hq) x)
  exact congrArg (GeometricDescent.atPoint B.functions x) (congrArg (fun z ↦
    (Descent.unitSection B.object.space.toRingedSpace T z).toMul.val)
    (t.line.edge_a p q (h.trans hp) (k.trans hq))).symm

end VolumeFrame
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.VolumeFrame.balance
#print axioms KT3.ResidueStalks.VolumeFrame.top_change
