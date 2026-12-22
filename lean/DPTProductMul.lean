import DPTProductCoordinates
import DPTProductIso

/-! # §2.1. Graded multiplication and its expression in compatible frames -/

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

open KT3.CI.DP.Hilbert.Graded
variable {k m : ℕ}

namespace Graded

def multiply (v : Rk T m) (u : Rk T k) : Rk T (k+m) :=
  (secOf T (k+m)).symm (Cancel.mul (R := T.A.object) (powerIso (base T) k m)
    (secOf T k u) (secOf T m v))

theorem encode_at (u : Rk T k) (x : T.X) :
    encode T k u x = T.A.object.value (point T x)
      (val (frame (base T) k (pick T x)) le_rfl (resM le_top (secOf T k u))) := rfl

theorem encode_multiply (v : Rk T m) (u : Rk T k) :
    encode T (k+m) (multiply v u) = encode T m v * encode T k u := by
  funext x
  rw [Pi.mul_apply,encode_at,encode_at,encode_at,multiply,AddEquiv.apply_symm_apply,
    Cancel.mul_res,read_power,map_mul,mul_comm]
end Graded

def gm {T : Stage} {m k : ℕ} : Rk T m →ₗ[ℂ] Rk T k →ₗ[ℂ] Rk T (k+m) where
  toFun v := {
    toFun := multiply v
    map_add' u w := by
      apply encode_injective T (k+m)
      rw [encode_multiply,map_add,map_add,encode_multiply,encode_multiply,mul_add]
    map_smul' c u := by
      apply encode_injective T (k+m)
      change encode T (k+m) (multiply v (c • u)) = encode T (k+m) (c • multiply v u)
      rw [encode_multiply,map_smul,map_smul,encode_multiply,mul_smul_comm] }
  map_add' v w := by
    apply LinearMap.ext
    intro u
    apply encode_injective T (k+m)
    change encode T (k+m) (multiply (v+w) u) =
      encode T (k+m) (multiply v u + multiply w u)
    rw [encode_multiply,map_add,map_add,encode_multiply,encode_multiply,add_mul]
  map_smul' c v := by
    apply LinearMap.ext
    intro u
    apply encode_injective T (k+m)
    change encode T (k+m) (multiply (c • v) u) = encode T (k+m) (c • multiply v u)
    rw [encode_multiply,map_smul,map_smul,encode_multiply,smul_mul_assoc]

theorem encode_gm (v : Rk T m) (u : Rk T k) :
    encode T (k+m) (gm v u) = encode T m v * encode T k u := encode_multiply v u

theorem gm_sheaf (v : Rk T m) (u : Rk T k) :
    secOf T (k+m) (gm v u) = Cancel.mul (R := T.A.object) (powerIso (base T) k m)
      (secOf T k u) (secOf T m v) :=
  (secOf T (k+m)).apply_symm_apply _

theorem encode_times (s : sec T.L.sheaf ⊤) (k : ℕ) (u : Rk T k) :
    encode T (k+1) (times s k u) = coordSec s * encode T k u := by
  have he : secOf T (k+1) (times s k u) = Cancel.mul (R := T.A.object)
      (HolBundle.Presentation.Tensor.iso (Line.power T.L k).data T.L.data)
      (secOf T k u) s :=
    (secOf T (k+1)).apply_symm_apply _
  funext x
  rw [Pi.mul_apply,encode_at,encode_at,he,Cancel.mul_res,read_step,map_mul,mul_comm]
  rfl

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Graded.multiply
#print axioms KT3.CI.DP.Hilbert.Graded.encode_at
#print axioms KT3.CI.DP.Hilbert.Graded.encode_multiply
#print axioms KT3.CI.DP.Hilbert.gm
#print axioms KT3.CI.DP.Hilbert.encode_gm
#print axioms KT3.CI.DP.Hilbert.gm_sheaf
#print axioms KT3.CI.DP.Hilbert.encode_times
