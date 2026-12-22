import DPTProductMul
import IdealSequence

/-! # §2.2. The degree zero and degree one pieces of the section algebra -/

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
open ProductBundle (lineIso)

theorem encode_zero_const (u : Rk T 0) (z : ℂ)
    (he : (lineIso T.A).hom.val.app (op ⊤) (secOf T 0 u) = T.A.object.scalar z) :
    encode T 0 u = fun _ => z := by
  funext x
  let U := (base T).family (pick T x)
  let h : U ≤ ⊤ := le_top
  have e := PresheafOfModules.naturality_apply (lineIso T.A).hom.val
    (homOfLE h).op (secOf T 0 u)
  change (lineIso T.A).hom.val.app (op U) (resM h (secOf T 0 u)) =
    resR (X := T.A.object.space.toRingedSpace) h
      ((lineIso T.A).hom.val.app (op ⊤) (secOf T 0 u)) at e
  rw [he] at e
  rw [encode_at,Graded.frame]
  exact (congrArg (T.A.object.value (point T x)) e).trans
    (T.A.object.value_const (point T x) z)

theorem const_mem (T : Stage) (z : ℂ) :
    (fun _ : T.X => z) ∈ LinearMap.range (encode T 0) := by
  let u : T.Global 0 := (lineIso T.A).inv.val.app (op ⊤) (T.A.object.scalar z)
  refine ⟨(secOf T 0).symm u,encode_zero_const _ z ?_⟩
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (fun f => f.val.app (op ⊤) (T.A.object.scalar z)) (lineIso T.A).inv_hom_id

theorem encode_zero_range (T : Stage) [CompactSpace T.X] [ConnectedSpace T.X] (f : T.X → ℂ) :
    f ∈ LinearMap.range (encode T 0) ↔ ∃ c : ℂ, f = fun _ => c := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨z,hz⟩ := KT3.IdealSequence.scalar (A := T.A)
      ((lineIso T.A).hom.val.app (op ⊤) (secOf T 0 u))
    exact ⟨z,encode_zero_const u z hz.symm⟩
  rintro ⟨z,rfl⟩
  exact const_mem T z

theorem coordSec_mem (s : sec T.L.sheaf ⊤) :
    coordSec s ∈ LinearMap.range (encode T 1) := by
  obtain ⟨u,hu⟩ := const_mem T 1
  refine ⟨times s 0 u,?_⟩
  change encode T (0+1) (times s 0 u) = coordSec s
  rw [encode_times,hu]
  exact mul_one _

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.encode_zero_const
#print axioms KT3.CI.DP.Hilbert.const_mem
#print axioms KT3.CI.DP.Hilbert.encode_zero_range
#print axioms KT3.CI.DP.Hilbert.coordSec_mem
