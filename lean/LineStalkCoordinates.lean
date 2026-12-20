module

public import ANNS.ChapterII.TensorStalkNaturality
public import ANNS.ChapterII.StalkHomDual
public import ANNS.ChapterII.StalkBasisFree
public import Mathlib.LinearAlgebra.Pi

/-! # Rank one coordinates for the dual of a morphism tensored by a line -/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open scoped TensorProduct Classical
namespace ANNS.ChapterII.Ringed.LineStalk
open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5600

universe u
variable {X : RingedSpace.{u}} {M N W : Modules.Mod X} {x : X}

theorem exists_coord (h : Rank M 1) (x : X) :
    Nonempty (stalk M x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) := by
  obtain ⟨q,hq,e⟩ := h
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  let b := (StalkBasis.basis (localBasis q i) hi).reindex (e i).some
  exact ⟨b.equivFun.trans (LinearEquiv.funUnique (Fin 1) _ _)⟩

section Algebra
variable {R A B D : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]

def readTensor (d : D ≃ₗ[R] R) (a : A ≃ₗ[R] R) :
    D ⊗[R] A ≃ₗ[R] R :=
  (TensorProduct.congr d a).trans (TensorProduct.lid R R)

theorem read_map (d : D ≃ₗ[R] R) (a : A ≃ₗ[R] R) (b : B ≃ₗ[R] R)
    (f : A →ₗ[R] B) (c : R) (hf : ∀ z, b (f z) = c * a z) (z : D ⊗[R] A) :
    readTensor d b (f.lTensor D z) = c * readTensor d a z := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add,map_add,map_add,hy,hz,mul_add]
  | tmul y z =>
    rw [LinearMap.lTensor_tmul]
    change d y * b (f z) = c * (d y * a z)
    rw [hf,mul_left_comm]

def readDual (a : A ≃ₗ[R] R) : Module.Dual R A ≃ₗ[R] R :=
  a.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)

theorem coeff (a : A ≃ₗ[R] R) (b : B ≃ₗ[R] R) (f : A →ₗ[R] B) (z : A) :
    b (f z) = b (f (a.symm 1)) * a z := by
  calc
    _ = b (f (a z • a.symm 1)) := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    _ = _ := by rw [map_smul, map_smul, smul_eq_mul, mul_comm]

theorem read_pre (a : A ≃ₗ[R] R) (b : B ≃ₗ[R] R) (f : A →ₗ[R] B)
    (v : Module.Dual R B) :
    readDual a (v.comp f) = b (f (a.symm 1)) * readDual b v := by
  change v (f (a.symm 1)) = b (f (a.symm 1)) * v (b.symm 1)
  rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
    LinearEquiv.symm_apply_apply]

end Algebra

abbrev Frame (M : Modules.Mod X) (x : X) :=
  stalk M x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x

abbrev twist (W M : Modules.Mod X) := (Modules.tensor (InternalHom.dual M)).obj W

def precomp (W : Modules.Mod X) (f : M ⟶ N) : twist W N ⟶ twist W M :=
  (tensorSecond W).map (X := InternalHom.dual N) (Y := InternalHom.dual M)
    (InternalHom.dualMap f)

def readTwist (w : Frame W x) (a : Frame M x) (h : FiniteLocallyFree M) :
    Frame (twist W M) x :=
  (tensorEquiv W (InternalHom.dual M) x).trans
    (readTensor w ((StalkHom.dualEquiv h x).trans (readDual a)))

theorem read_precomp (w : Frame W x) (a : Frame M x) (b : Frame N x)
    (h : FiniteLocallyFree M) (k : FiniteLocallyFree N) (f : M ⟶ N)
    (z : stalk (twist W N) x) :
    readTwist w a h (pointMap x (precomp W f) z) =
      b (pointMap x f (a.symm 1)) * readTwist w b k z := by
  unfold readTwist precomp
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  refine (congrArg (readTensor w ((StalkHom.dualEquiv h x).trans (readDual a)))
    (tensorEquiv_second (M := W) (InternalHom.dualMap f) (x := x) z)).trans ?_
  apply read_map
  intro v
  rw [LinearEquiv.trans_apply, StalkHom.dualEquiv_map h k, LinearEquiv.trans_apply]
  exact read_pre a b _ _

end ANNS.ChapterII.Ringed.LineStalk
#print axioms ANNS.ChapterII.Ringed.LineStalk.exists_coord
#print axioms ANNS.ChapterII.Ringed.LineStalk.coeff
#print axioms ANNS.ChapterII.Ringed.LineStalk.read_precomp
