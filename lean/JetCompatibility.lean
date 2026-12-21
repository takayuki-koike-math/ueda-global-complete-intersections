import Lemma24

/-! # Compatibility modulo powers of the defining ideal

A higher truncation has the same image modulo each earlier ideal power.
The transition even holds between different truncations at that order. -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable {d m : ℕ} {u v : J → X → ℂ} {f g : Site U → ℕ → ℂ}
open KT3.Jet (Order)


theorem coherent_order (hf : P.FormalCorrection N f) (le : m ≤ d) :
    P.Along (m+2) (fun j x => P.finiteRoot f m j x - P.finiteRoot f d j x) := by
  by_cases hd : d = 0
  · obtain rfl : m = d := by omega
    exact fun _ _ _ => Jet.Order.of_zero (Eventually.of_forall fun _ => sub_self _)
  have hi := P.truncate_type (P.root_system hf.finite (Nat.pos_of_ne_zero hd)) le
  exact P.root_agrees hf.formal.1 hi (hf.formal.2 _ _ hi)

def CompatibleJets (N : Edges U Torus) (f : Site U → ℕ → ℂ) : Prop :=
  (∀ m d : ℕ, m ≤ d → ∀ j p, p ∈ U j →
    IdealOrder i (i.val.base p) (m+2) (fun x => P.finiteRoot f m j x - P.finiteRoot f d j x)) ∧
  ∀ m d : ℕ, m ≤ d → ∀ j k p, p ∈ U j → p ∈ U k →
    IdealOrder i (i.val.base p) (m+2)
      (fun x => transition N j k p * P.finiteRoot f d k x - P.finiteRoot f m j x)

theorem compatible_jets (hf : P.FormalCorrection N f) : P.CompatibleJets N f := by
  constructor
  · intro m d le j p hj
    exact (P.order_iff_ideal ((P.trace j p).mpr hj)).mp (P.coherent_order hf le j p hj)
  intro m d le j k p hj hk
  apply (P.order_iff_ideal ((P.trace j p).mpr hj)).mp
  have h := (P.order_iff_ideal ((P.trace j p).mpr hj)).mpr (hf.ideal d j k p hj hk)
  have a := h.lower (P.jet_w hj) (Nat.add_le_add_right le 2)
  have b := P.coherent_order hf le j p hj
  apply (a.diff b).congr
  exact Eventually.of_forall fun x => by dsimp; ring

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.coherent_order
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.compatible_jets
