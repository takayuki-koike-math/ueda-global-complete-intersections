import DPTProduct
import DPKPCutRestrict
import ANNS.ChapterII.PullbackTensorMap

/-! # §2.2. The zero set in the power frames and restriction to a divisor -/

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
open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence
variable {S : Stage} {m n k : ℕ}


theorem encode_zero_iff (u : Rk T k) (x : T.X) :
    encode T k u x = 0 ↔ x ∈ Strict.zeroSet (fun _ : Fin 1 => secOf T k u) 0 := by
  let a := Graded.frame (Graded.base T) k (pick T x)
  have hx : x ∈ (Graded.base T).family (pick T x) := (point T x).property
  rw [Strict.zero_iff _ a hx]
  exact iff_of_eq (congrArg (· = 0)
    (components_val (fun _ : Fin 1 => secOf T k u) a le_rfl (point T x) 0).symm)

theorem encode_zeros (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n) :
    ∃ p ∈ LinearMap.range (encode T m), ∀ x, p x = 0 ↔ x ∈ Set.range C.i.val.base := by
  let u := (secOf T m).symm C.definingSection
  refine ⟨encode T m u,⟨u,rfl⟩,fun x => ?_⟩
  rw [encode_zero_iff,show secOf T m u = _ from (secOf T m).apply_symm_apply _]
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame (Line.power T.L m).rank x
  rw [Strict.zero_iff _ a hw]
  constructor
  · intro hz
    exact C.zeros _ W a hw (funext fun j => by rw [Subsingleton.elim j 0]; exact hz)
  rintro ⟨y,rfl⟩
  exact congrFun (C.simple.at_frame y a hw).1 0

namespace Graded
variable (i : S.A.object ⟶ T.A.object) (e : S.M k ≅ FlatIdeal.pull i (T.M k))

def restrictMap : Rk T k →ₗ[ℂ] Rk S k where
  toFun u := (secOf S k).symm (e.inv.val.app (op ⊤)
    (PullbackStalk.pullSection (ringed i) (T.M k) ⊤ (secOf T k u)))
  map_add' u v := by
    rw [map_add,PullbackTensor.pullSection_add,map_add,map_add]
  map_smul' c u := by
    apply (secOf S k).injective
    rw [AddEquiv.apply_symm_apply,secOf_smul,FramePullback.pullSection_smul,map_smul]
    change (i.val.c.app (op ⊤) (T.A.object.scalar c)) • _ = secOf S k (c • _)
    rw [i.property,secOf_smul,AddEquiv.apply_symm_apply]

theorem restrict_eq (u : Rk T k) :
    e.hom.val.app (op ⊤) (secOf S k (restrictMap i e u)) =
      PullbackStalk.pullSection (ringed i) (T.M k) ⊤ (secOf T k u) := by
  let v := PullbackStalk.pullSection (ringed i) (T.M k) ⊤ (secOf T k u)
  change e.hom.val.app (op ⊤) (secOf S k ((secOf S k).symm (e.inv.val.app (op ⊤) v))) = v
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (fun f => f.val.app (op ⊤) v) e.inv_hom_id

theorem restrict_zeros (u : Rk T k) (y : S.X) :
    encode S k (restrictMap i e u) y = 0 ↔ encode T k u (i.val.base y) = 0 := by
  rw [encode_zero_iff,encode_zero_iff]
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame (Line.power T.L k).rank (i.val.base y)
  let d := CLPT.BundleFrame.move e (FlatIdeal.along i a)
  have hy : y ∈ FlatIdeal.pre i W := hw
  rw [Strict.zero_iff _ d hy,Strict.zero_iff _ a hw]
  let t : Fin 1 → sec (T.M k) ⊤ := fun _ => secOf T k u
  rw [← first_eval i t a hw 0]
  let z : FlatIdeal.pre i W := ⟨y,hy⟩
  rw [components_val _ d le_rfl z 0,components_val (pullFirst i t) _ le_rfl z 0]
  have hr := CLPT.res_apply e.hom (show FlatIdeal.pre i W ≤ ⊤ from le_top)
    (secOf S k (restrictMap i e u))
  rw [restrict_eq] at hr
  exact iff_of_eq (congrArg (fun v => S.A.object.value z (val (FlatIdeal.along i a) le_rfl v) = 0)
    hr.symm)

end Graded

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.encode_zero_iff
#print axioms KT3.CI.DP.Hilbert.encode_zeros
#print axioms KT3.CI.DP.Hilbert.Graded.restrictMap
#print axioms KT3.CI.DP.Hilbert.Graded.restrict_eq
#print axioms KT3.CI.DP.Hilbert.Graded.restrict_zeros
