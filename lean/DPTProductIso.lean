import DPTProductFrame

/-! # §2.1. Tensor frames on arbitrary pairs of powers -/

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

namespace Graded
open KT3.ResidueStalks.VolumeFrame (shrink)
open RankDescent (pureTensor)

variable (c : Framing (baseSheaf T)) (k m : ℕ) {U : Opens T.X}

abbrev pairSheaf (T : Stage) (k m : ℕ) : CurveIndex.Mod T.A.object :=
  (Modules.tensor (T.M m)).obj (T.M k)

def pairFrame (i : c.I) : Frame (pairSheaf T k m) (c.family i) :=
  shrink (((cover c k).tensorFraming (cover c m)).frame (i,i)) (le_inf le_rfl le_rfl)

theorem read_pair (i : c.I) (h : U ≤ c.family i) (u : sec (T.M k) U)
    (v : sec (T.M m) U) :
    val (pairFrame c k m i) h (pureTensor u v) =
      val (frame c k i) h u * val (frame c m i) h v :=
  Cancel.read_mul (R := T.A.object) (Iso.refl (pairSheaf T k m))
    (cover c k) (cover c m) i i h h u v

theorem change_pair (i j : c.I) (h : U ≤ c.family i) (l : U ≤ c.family j)
    (z : sec (pairSheaf T k m) U) :
    val (pairFrame c k m i) h z =
      coeff (c.frame i) (c.frame j) h l ^ (k+m) * val (pairFrame c k m j) l z := by
  let u := vec (frame c k j) l 1
  let v := vec (frame c m j) l 1
  let w := pureTensor u v
  have hw : val (pairFrame c k m j) l w = 1 := by
    rw [read_pair c k m j l u v]
    unfold u v
    rw [val_vec,val_vec,mul_one]
  have hv : val (pairFrame c k m i) h w = coeff (c.frame i) (c.frame j) h l ^ (k+m) := by
    rw [read_pair c k m i h u v,change_frame c k i j h l,change_frame c m i j h l,pow_add]
    unfold u v
    rw [val_vec,val_vec,mul_one,mul_one]
  have eq := Framing.val_change (pairFrame c k m i) (pairFrame c k m j) h l w
  rw [hw,mul_one,hv] at eq
  rw [Framing.val_change (pairFrame c k m i) (pairFrame c k m j) h l,← eq]

def pairCoord (i : c.I) (h : U ≤ c.family i) :
    sec (pairSheaf T k m) U ≃ₗ[Descent.R T.A.object.space.toRingedSpace U] sec (T.M (k+m)) U :=
  (Framing.coord (pairFrame c k m i) h).trans (Framing.coord (frame c (k+m) i) h).symm

def pairMap : LocalMap (pairSheaf T k m) (T.M (k+m)) c.family where
  map i _ h := (pairCoord c k m i h).toLinearMap
  natural := by
    intro i U V h l z
    change resM l (vec (frame c (k+m) i) h (val (pairFrame c k m i) h z)) =
      vec (frame c (k+m) i) (l.trans h) (val (pairFrame c k m i) (l.trans h) (resM l z))
    rw [val_res,vec_res]
  agree := by
    intro i j U h l z
    apply (Framing.coord (frame c (k+m) i) h).injective
    change val (frame c (k+m) i) h (vec (frame c (k+m) i) h (val (pairFrame c k m i) h z)) =
      val (frame c (k+m) i) h (vec (frame c (k+m) j) l (val (pairFrame c k m j) l z))
    rw [val_vec,change_pair c k m i j h l,change_frame c (k+m) i j h l,val_vec]

def powerIso : pairSheaf T k m ≅ T.M (k+m) :=
  (pairMap c k m).iso c.total (fun i _ h => (pairCoord c k m i h).bijective)

theorem read_power (i : c.I) (h : U ≤ c.family i) (u : sec (T.M k) U) (v : sec (T.M m) U) :
    val (frame c (k+m) i) h (Cancel.mul (R := T.A.object) (powerIso c k m) u v) =
      val (frame c k i) h u * val (frame c m i) h v := by
  have he := (pairMap c k m).formula c.total (pureTensor u v) i le_rfl h
  rw [Framing.resM_id,Framing.resM_id] at he
  change val (frame c (k+m) i) h ((pairMap c k m).app c.total (pureTensor u v)) = _
  rw [he]
  change val (frame c (k+m) i) h (vec (frame c (k+m) i) h
    (val (pairFrame c k m i) h (pureTensor u v))) = _
  rw [val_vec,read_pair]

end Graded

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Graded.pairSheaf
#print axioms KT3.CI.DP.Hilbert.Graded.pairFrame
#print axioms KT3.CI.DP.Hilbert.Graded.read_pair
#print axioms KT3.CI.DP.Hilbert.Graded.change_pair
#print axioms KT3.CI.DP.Hilbert.Graded.pairCoord
#print axioms KT3.CI.DP.Hilbert.Graded.pairMap
#print axioms KT3.CI.DP.Hilbert.Graded.powerIso
#print axioms KT3.CI.DP.Hilbert.Graded.read_power
