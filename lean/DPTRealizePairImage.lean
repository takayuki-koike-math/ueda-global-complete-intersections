import DPTRealize
import DPKPParts
import DPKPDomain
import DPBertiniComplete

/-! # §2.2. Identifying the graded quotient by the first two sections -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Down.Bertini KT3.CI.DP.Hilbert.Graded


variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    (s : Fin 3 → sec T.L.sheaf ⊤)

def oneCut : Levels T.X := cut (system T) ⊥ 1 (coordSec (s 0))

def twoCut : Levels T.X := cut (system T) (oneCut s) 1 (coordSec (s 1))

private theorem part_image_step (j : Fin 3) :
    (fun k => (part s (j.val+1) k).map (encode T k)) =
      cut (system T) (fun k => (part s j.val k).map (encode T k)) 1 (coordSec (s j)) := by
  funext k
  cases k with
  | zero =>
    rw [cut_lt (by decide : 0 < 1)]
    rfl
  | succ k =>
    have he : (encode T (k+1)).comp (times (s j) k) =
        (LinearMap.mul ℂ (T.X → ℂ) (coordSec (s j))).comp (encode T k) :=
      LinearMap.ext (encode_times (s j) k)
    have hr := congrArg LinearMap.range he
    rw [LinearMap.range_comp,LinearMap.range_comp] at hr
    rw [part_step,Submodule.map_sup,hr,cut,ite_eq_left (Nat.le_add_left 1 k),Nat.add_sub_cancel]
    rfl

theorem oneCut_image : oneCut s = fun k => (part s 1 k).map (encode T k) := by
  have hp : (fun k => (part s 0 k).map (encode T k)) = (⊥ : Levels T.X) := by
    funext k
    rw [part_zero,Submodule.map_bot]
    rfl
  rw [oneCut,← hp]
  exact (part_image_step s 0).symm

theorem twoCut_image : twoCut s = fun k => (part s 2 k).map (encode T k) := by
  rw [twoCut,oneCut_image]
  exact (part_image_step s 1).symm

theorem dim_two (k : ℕ) : dimQ (system T) (twoCut s) k = quotientDim s 2 k := by
  let _ := finite_global (Line.power T.L k)
  have hs := LinearMap.finrank_range_of_inj (f := encode T k) (encode_injective T k)
  have hp := LinearMap.finrank_range_of_inj (f := (encode T k).comp (part s 2 k).subtype)
    ((encode_injective T k).comp (part s 2 k).subtype_injective)
  rw [LinearMap.range_comp,Submodule.range_subtype] at hp
  have hd := (part s 2 k).finrank_quotient_add_finrank
  rw [dimQ,twoCut_image,hp]
  change Module.finrank ℂ (LinearMap.range (encode T k)) - _ = _
  rw [hs,← hd,Nat.add_sub_cancel]
  rfl

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.oneCut
#print axioms KT3.CI.DP.Hilbert.Third.twoCut
#print axioms KT3.CI.DP.Hilbert.Third.oneCut_image
#print axioms KT3.CI.DP.Hilbert.Third.twoCut_image
#print axioms KT3.CI.DP.Hilbert.Third.dim_two
