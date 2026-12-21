import CorrectionLaurent
import NormalNegativeEdge

/-! # Transport the order-one gluing condition to the ambient manifold -/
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

variable (a : Site U → ℕ → ℂ) (c : Site U → ℂ) {m : ℕ}

open KT3.FlatPicard (negative negative_transition)
theorem finite_overlap (hn : P.Normalized N) (h : ∀ D ∈ P.tests hn, D.Compatible a c m)
    (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
    (fun x => transition (negative N m) j k p *
        Leading.value m (finiteData a c) k (P.projectBase k x) (P.w k x) -
        Leading.value m (finiteData a c) j (P.projectBase j x) (P.w j x))
      =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j := by
  obtain ⟨r,hr,he⟩ := (h _ (P.tested hn hj hk)).2.2
  have hy := P.inside hj
  have ht : ContinuousAt (P.c j) (show X from i.val.base p) := (P.c j).continuousAt hy
  have hr' : AnalyticAt ℂ r (P.c j (i.val.base p)) := hr
  apply GeometricOverlap.isBigO_of_quotient (e := r ∘ (P.c j)) (hr'.continuousAt.comp (f := (P.c j : X → H (n+1))) ht)
  change ∀ᶠ z in 𝓝 (P.z j p), P.variableAt j j z ≠ 0 →
    (transition N j k p)⁻¹ ^ m *
        (poleSum a m (P.indexAt j hk z) (P.variableAt j k z) + c (P.indexAt j hk z)) -
        (poleSum a m (P.indexAt j hj z) (P.variableAt j j z) + c (P.indexAt j hj z)) =
      P.variableAt j j z * r z at he
  filter_upwards [ht.eventually he,(P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj),
    (P.W k).isOpen.eventually_mem ((P.trace k p).mpr hk)] with x e hx hx' hw
  rw [negative_transition,P.finite_value a c m hk hx',P.finite_value a c m hj hx]
  simp only [variableAt,indexAt,(P.c j).left_inv (P.src j hx)] at e
  exact e hw

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_overlap
