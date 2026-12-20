import GlobalResidue

/-! # The sign and the local formula in unscaled holomorphic coordinates

Place df before the d covectors of a decomposable d-form.
Evaluation on the transverse vector and the d tangent columns
cancels df on the first vector and gives precisely the pullback minor.
-/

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

open Descent.Frame ScalarRestriction VolumeFrame
open ANNS.ChapterIII.ComplexTangent AnalyticGeometry.Adjunction
namespace LogForm
open Volume Matrix
open scoped Matrix
variable {d : ℕ}

/-- The coordinate matrix of df followed by α₁,...,α_d. -/
def rows (l : Row d) (α : Fin d → Row d) : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  Matrix.of fun i j => (Fin.cases (motive := fun _ => Row d) l α i) (Pi.single j 1)

/-- The pullbacks of α₁,...,α_d by the tangent map. -/
def restricted (α : Fin d → Row d) (t : FrameMap d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => α i (t (Pi.single j 1))

theorem eval_row (l : Row d) (α : Fin d → Row d) (i : Fin (d+1)) (x : H (d+1)) :
    (rows l α *ᵥ x) i = (Fin.cases (motive := fun _ => Row d) l α i) x := by
  let a : Row d := Fin.cases (motive := fun _ => Row d) l α i
  have he : ∑ j : Fin (d+1), x j • (Pi.single j (1:ℂ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg a he
  rw [map_sum] at h
  simpa only [map_smul,smul_eq_mul,mul_comm,rows,Matrix.of_apply,Matrix.mulVec,dotProduct,a]
    using h

theorem normal_first (l : Row d) (α : Fin d → Row d) (t : FrameMap d) (w : H (d+1))
    (ha : ∀ x, l (t x) = 0) (hw : l w ≠ 0) :
    Volume.ratio l t w * (rows l α).det = (restricted α t).det := by
  let c : H (d+1) := fun i => (Fin.cases (motive := fun _ => Row d) l α i) w
  have he : rows l α * columns w t = block c (restricted α t) := by
    ext i j
    cases j using Fin.cases with
    | zero => exact eval_row l α i w
    | succ j =>
      have h := eval_row l α i (t (Pi.single j 1))
      cases i using Fin.cases with
      | zero => exact h.trans (ha _)
      | succ k => exact h
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,block_det] at hd
  change _ = l w * _ at hd
  rw [Volume.ratio,div_mul_eq_mul_div,mul_comm, hd,mul_div_cancel_left₀ _ hw]

end LogForm

namespace Global
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {i : A.object ⟶ AX.object} [T2Space X] [SecondCountableTopology X] [Nonempty Y]
    (hi : ClosedEmbedding.Presentation i) {bx : AX.Pure (d+1)} {by' : A.Pure d}
    (P : Patch i bx by') {T : Opens X} (h : T ≤ P.U)
    (z : sec (pole i bx) T)

def numerator : AX.Ring T :=
  val P.ambient h (InternalHom.atOpen
    ((KT3.PoleFrame.comparison (rank_one hi bx by').finite (Tangent.omega bx (d+1))).hom.val.app
      (op T) z) le_rfl (vec P.a h 1))

def trace : A.Ring (pre i.val.toShHom T) :=
  val P.tangential (ScalarRestriction.mono i.val.toShHom h)
    ((residue hi bx by').val.app (op T) z)

theorem unscaled (y : pre i.val.toShHom T) :
    (trace hi P h z).val y = P.weight y.val *
      (numerator hi P h z).val ⟨i.val.base y.val,y.property⟩ := by
  let k := ScalarRestriction.mono i.val.toShHom h
  have he : resR k ((P.factor hi)⁻¹).val * (show Descent.R A.object.space.toRingedSpace (pre i.val.toShHom T) from trace hi P h z) =
      scalar i.val.toShHom T (numerator hi P h z) := formula hi bx by' P h z
  have eq := congrArg (fun r => resR k (P.factor hi).val * r) he
  dsimp only at eq
  rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul] at eq
  have e := congrArg (fun a : A.Ring (pre i.val.toShHom T) => a.val y) eq
  exact e.trans (congrArg (P.weight y.val * ·) (Atlas.pullback i T (numerator hi P h z) y))

/-- The coordinate expression of Res((df/f) ∧ α₁ ∧ ... ∧ α_d).
The coefficient c can absorb an arbitrary holomorphic multiplier at the point. -/
theorem df_first (y : pre i.val.toShHom T) (α : Fin d → Volume.Row d) (c : ℂ)
    (hz : (numerator hi P h z).val ⟨i.val.base y.val,y.property⟩ =
      (LogForm.rows (grad bx P.q (Atlas.extend (eqn P.a)) (i.val.base y.val)) α).det * c) :
    (trace hi P h z).val y =
      (LogForm.restricted α (mapD bx by' i.val.base P.p P.q y.val)).det * c := by
  have hp : i.val.base y.val ∈ P.U := h y.property
  have ht := Volume.annihilate bx by' (immersion hi).regular (P.domain hp) (P.sourceX hp)
    (Atlas.extend_good (eqn P.a) hp) (zero_eventually y.val hp P.a)
  rw [unscaled,hz,← mul_assoc]
  exact congrArg (· * c) (LogForm.normal_first _ _ _ P.w ht (P.transverse y.val hp))

end Global
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.LogForm.normal_first
#print axioms KT3.ResidueStalks.Global.unscaled
#print axioms KT3.ResidueStalks.Global.df_first
