import DPKPCoprime
import VolumeFrame

/-! # §2.2. Compatible frames for the tensor powers of the fundamental bundle -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding AnalyticGeometry
open scoped Topology Classical TensorProduct
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open CurveIndex
variable {T : Stage}

abbrev Rk (T : Stage) (k : ℕ) := Global (Line.power T.L k)

namespace Graded
open KT3.ResidueStalks.VolumeFrame (shrink)
open HolBundle.Presentation.Tensor (iso)

abbrev baseSheaf (T : Stage) : CurveIndex.Mod T.A.object := T.L.sheaf

def base (T : Stage) : Framing (baseSheaf T) :=
  ((Framing.frames_iff (M := T.L.sheaf)).mpr T.L.rank).some

variable (c : Framing (baseSheaf T))

def frame : (k : ℕ) → (i : c.I) → Frame (T.M k) (c.family i)
  | 0, i => ((Descent.trivial _).transport (ProductBundle.lineIso T.A)).frame (c.family i)
  | k+1, i =>
    let d : Framing (T.M k) := ⟨c.I,c.family,c.total,frame k⟩
    let E := iso (Line.power T.L k).data T.L.data
    shrink ((Cancel.frames (R := T.A.object) E d c).frame (i,i)) (le_inf le_rfl le_rfl)

def cover (k : ℕ) : Framing (T.M k) := ⟨c.I,c.family,c.total,frame c k⟩

variable {U V : Opens T.X}

theorem read_step (k : ℕ) (i : c.I) (h : U ≤ c.family i)
    (u : sec (T.M k) U) (s : sec (baseSheaf T) U) :
    val (frame c (k+1) i) h
      (Cancel.mul (R := T.A.object) (iso (Line.power T.L k).data T.L.data) u s) =
      val (frame c k i) h u * val (c.frame i) h s := by
  exact Cancel.read_mul (R := T.A.object) (iso (Line.power T.L k).data T.L.data)
    (cover c k) c i i h h u s

theorem change_frame (k : ℕ) (i j : c.I) (h : U ≤ c.family i)
    (l : U ≤ c.family j) (u : sec (T.M k) U) :
    val (frame c k i) h u =
      coeff (c.frame i) (c.frame j) h l ^ k * val (frame c k j) l u := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,frame,frame]
    rfl
  | succ k ih =>
    let E := iso (Line.power T.L k).data T.L.data
    let v := vec (frame c k j) l 1
    let t := vec (c.frame j) l 1
    let w : sec (T.M (k+1)) U := Cancel.mul (R := T.A.object) E v t
    have hw : val (frame c (k+1) j) l w = 1 := by
      rw [read_step c k j l v t]
      unfold v t
      rw [val_vec,val_vec,mul_one]
    have hv : val (frame c (k+1) i) h w = coeff (c.frame i) (c.frame j) h l ^ (k+1) := by
      rw [read_step c k i h v t,ih,pow_succ]
      unfold v t
      rw [val_vec,mul_one]
      rfl
    have eq := Framing.val_change (frame c (k+1) i) (frame c (k+1) j) h l w
    rw [hw,mul_one, hv] at eq
    rw [Framing.val_change (frame c (k+1) i) (frame c (k+1) j) h l,← eq]

end Graded

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Rk
#print axioms KT3.CI.DP.Hilbert.Graded.baseSheaf
#print axioms KT3.CI.DP.Hilbert.Graded.base
#print axioms KT3.CI.DP.Hilbert.Graded.frame
#print axioms KT3.CI.DP.Hilbert.Graded.cover
#print axioms KT3.CI.DP.Hilbert.Graded.read_step
#print axioms KT3.CI.DP.Hilbert.Graded.change_frame
