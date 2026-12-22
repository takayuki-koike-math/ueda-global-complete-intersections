import DPTViewAdd

/-! # The ideal of the next smooth member of the auxiliary flag -/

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

variable [T2Space T.X] [CompactSpace T.X] {p : X → ℂ}

/-- A section vanishes on the next member precisely when its restriction
to the current member is divisible by the lifted equation. -/
theorem View.division (v : View B T i)
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n)
    (g : T.L.data.Metric) (hg : g.IsPositive) (hp : p ∈ B.R m)
    (hz : ∀ y, p (i y) = 0 ↔ y ∈ Set.range C.i.val.base)
    (hr : Regular B (van B i) m p) :
    cut B (van B i) m p = van B (i ∘ C.i.val.base) := by
  funext k
  by_cases hk : k < m
  · rw [cut_lt hk]
    refine le_antisymm (fun u hu => mem_van.mpr
      ⟨(mem_van.mp hu).1,fun y => (mem_van.mp hu).2 _⟩) ?_
    let _ := finite_global (Line.power T.L k)
    obtain ⟨f,_,ef⟩ := v k
    have d := restrict_kernel (T := T) C g hg k
    rw [ite_eq_right (not_le.mpr hk)] at d
    have e : (⊥ : Submodule ℂ (Rk T k)) = along T k C.i.val.base :=
      Submodule.eq_of_le_of_finrank_le bot_le (by simpa using d)
    intro u hu
    let U : B.R k := ⟨u,(mem_van.mp hu).1⟩
    apply (restrict_zero ef U).mp
    rw [← Submodule.mem_bot ℂ,e,mem_along]
    exact fun y => (ef U _).mpr ((mem_van.mp hu).2 y)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hk)
  refine le_antisymm ?_ (v.divide_add C g hg hp hz hr l)
  intro u hu
  obtain ⟨w,hw,he⟩ := cut_add.mp hu
  obtain ⟨ha,hb⟩ := mem_van.mp he
  refine mem_van.mpr ⟨?_,fun y => ?_⟩
  · exact (Submodule.sub_mem_iff_left _ (B.mul hp hw)).mp ha
  have e := hb (C.i.val.base y)
  rw [Pi.sub_apply,Pi.mul_apply,(hz _).mpr ⟨y,rfl⟩,zero_mul,sub_zero] at e
  exact e

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.View.division
