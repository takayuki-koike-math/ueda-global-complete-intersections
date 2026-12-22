import DPKPProduct
import ANNS.ChapterIII.LineSectionZeros
import ANNS.ChapterIII.CoprimeSections

/-! # §2.2. Reading multiplication in compatible tensor frames -/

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

open RankDescent (pureTensor pureTensor_res)
open CurveIndex
open QuotientCoherence (germAt)
namespace Cancel
variable {R : LocRingSpC} {M L N P : CurveIndex.Mod R} {U V : Opens R.space}
    (E : (Modules.tensor L).obj M ≅ N) (a : Framing M) (b : Framing L)

def mul (u : sec M U) (s : sec L U) : sec N U :=
  E.hom.val.app (op U) (pureTensor u s)

theorem mul_res (h : V ≤ U) (u : sec M U) (s : sec L U) :
    resM h (mul E u s) = mul E (resM h u) (resM h s) := by
  rw [mul,mul,← pureTensor_res]
  exact (PresheafOfModules.naturality_apply E.hom.val (homOfLE h).op _).symm

def frames : Framing N := (a.tensorFraming b).transport E.symm

theorem iso_pure (u : sec M U) (s : sec L U) :
    (a.tensorIso b).hom.val.app (op U) (pureTensor u s) = a.pairSec b u s := by
  let X := R.space.toRingedSpace
  have he := ((Twist.adj X).homEquiv _ _).apply_symm_apply (a.preTensor b)
  rw [Adjunction.homEquiv_unit] at he
  exact congrArg (fun g => g.app (op U) (u ⊗ₜ[Descent.R X U] s)) he

theorem read_mul (i : a.I) (j : b.I) (h : U ≤ a.family i) (k : U ≤ b.family j)
    (u : sec M U) (s : sec L U) :
    val ((frames E a b).frame (i,j)) (le_inf h k) (mul E u s) =
      val (a.frame i) h u * val (b.frame j) k s := by
  have ee : E.inv.val.app (op U) (mul E u s) = pureTensor u s :=
    congrArg (fun f => f.val.app (op U) (pureTensor u s)) E.hom_inv_id
  change (a.prodAtlas b).read (i,j) (le_inf h k)
    ((a.tensorIso b).hom.val.app (op U) (E.inv.val.app (op U) (mul E u s))) = _
  rw [ee,iso_pure]
  exact a.read_pair b (i,j) (le_inf h k) u s

end Cancel

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Cancel.mul
#print axioms KT3.CI.DP.Hilbert.Cancel.mul_res
#print axioms KT3.CI.DP.Hilbert.Cancel.frames
#print axioms KT3.CI.DP.Hilbert.Cancel.iso_pure
#print axioms KT3.CI.DP.Hilbert.Cancel.read_mul
