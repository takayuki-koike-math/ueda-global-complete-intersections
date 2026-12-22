import DPKPFinalDegree
import DPKPTestJet
import DPKPTwoPoints
import DPKPDomain
import DPKPProductCommute

/-! # KP 2.2(ii) by successive section ideals in the original manifold -/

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

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {T : Stage} {n : ℕ}

/-- The remaining cancellation tests. The first is automatic on the
connected manifold. The subsequent ones are taken modulo earlier equations. -/
def Cancellation (s : Fin n → sec T.L.sheaf ⊤) : Prop :=
  ∀ j : Fin n, 0 < j.val → ∀ᶠ k in atTop, ∀ u : Global (Line.power T.L k),
    times (s j) k u ∈ part s j.val (k+1) → u ∈ part s j.val k

variable [T2Space T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

theorem regular_of_cancel (s : Fin n → sec T.L.sheaf ⊤) (hc : Complete s)
    (h : Cancellation s) : RegularCuts s := by
  intro j
  by_cases hj : 0 < j.val
  · filter_upwards [h j hj] with k hk
    exact le_antisymm (fun u hu => hk u hu) (part_le_comap s j k)
  have hne : s j ≠ 0 := by
    let c : H n := fun i => if i = j then 1 else 0
    have hz : c ≠ 0 := fun e => by simpa [c] using congrFun e j
    have hv := hc.nonzero hz
    simpa [c,ite_smul] using hv
  refine Eventually.of_forall fun k => ?_
  rw [show j.val = 0 by omega,part_zero,part_zero,Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr (times_injective (s j) hne k)

variable [CompactSpace T.X] {r : ℕ}
variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd in
theorem point_of_cancellation (s : Fin (r+2) → sec T.L.sheaf ⊤)
    (hc : Complete s) (h : Cancellation s) : PointCondition b := by
  obtain ⟨p,hp'⟩ := exists_base b hm hp he hd
  obtain ⟨u,hu⟩ := eventually_atTop.mp
    (degree_one_quotient b hm hp he hd s (regular_of_cancel s hc h))
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  obtain ⟨v,hv⟩ := formula_191 T.L g hg
  let k := u+v
  have hi := hv (k+1) (by unfold k; omega)
  have hq := hu (k+1) (by unfold k; omega)
  exact ⟨p,fun q => ⟨fun hq' => base_unique s k hq hi hq' hp',fun e => e.symm ▸ hp'⟩,
    base_simple b s hc hp' k hq hi⟩

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.regular_of_cancel
#print axioms KT3.CI.DP.Hilbert.point_of_cancellation
