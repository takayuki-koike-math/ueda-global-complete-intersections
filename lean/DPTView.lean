import DPTRealize
import DPTProductKernel
import DPTChain

/-! # Ambient sections along the smooth flag -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding



open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {X : Type}

open KT3.CI.DP.Hilbert.Graded
variable {B : Series X} {T S : Stage} {i : T.X → X} {m n k : ℕ}

/-- Restrictions onto a flag member, keeping only the frame-independent zero test. -/
def View (B : Series X) (T : Stage) (i : T.X → X) : Prop :=
  ∀ k, ∃ f : B.R k →ₗ[ℂ] Rk T k, Function.Surjective f ∧
    ∀ (u : B.R k) (y : T.X), encode T k (f u) y = 0 ↔ u.val (i y) = 0

def van (B : Series X) {Y : Type} (i : Y → X) : Levels X := fun k =>
  { carrier := {u | u ∈ B.R k ∧ ∀ y, u (i y) = 0}
    zero_mem' := ⟨(B.R k).zero_mem,fun _ => rfl⟩
    add_mem' := fun {a b} ha hb => ⟨(B.R k).add_mem ha.1 hb.1,fun y => by
      rw [Pi.add_apply,ha.2 y,hb.2 y,add_zero]⟩
    smul_mem' := fun c a ha => ⟨(B.R k).smul_mem c ha.1,fun y => by
      rw [Pi.smul_apply,ha.2 y,smul_zero]⟩ }

theorem mem_van {Y : Type} {j : Y → X} {u : X → ℂ} :
    u ∈ van B j k ↔ u ∈ B.R k ∧ ∀ y, u (j y) = 0 := Iff.rfl

theorem van_id (B : Series X) : van B id = ⊥ := by
  funext k
  ext u
  change u ∈ van B id k ↔ u ∈ (⊥ : Layer X)
  rw [mem_van,Submodule.mem_bot]
  exact ⟨fun h => funext h.2,by rintro rfl; exact ⟨(B.R k).zero_mem,fun _ => rfl⟩⟩

theorem view_id (T : Stage) [T2Space T.X] [CompactSpace T.X] :
    View (system T) T id := by
  intro k
  let e := LinearEquiv.ofInjective (encode T k) (encode_injective T k)
  refine ⟨e.symm.toLinearMap,e.symm.surjective,fun u y => ?_⟩
  have h : encode T k (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  change encode T k (e.symm u) y = 0 ↔ u.val y = 0
  rw [h]

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.view_id
#print axioms KT3.CI.DP.Hilbert.Third.van_id
#print axioms KT3.CI.DP.Hilbert.Third.mem_van
