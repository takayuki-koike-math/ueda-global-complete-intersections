import FlatExtensionDomain

/-! # Flat extensions on the specified cover of a neighborhood -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open OrderedCech.Comparison OrderedCech.TopologicalComparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open scoped Topology Classical

namespace KT3.FlatExtension
noncomputable section
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} {J G : Type} [AddCommGroup G]
    {U : J → Opens Y} {W : J → Opens X} (f : Y ⟶ X)
    (h : ∀ j p, f p ∈ W j ↔ p ∈ U j) (cov : iSup U = ⊤)

theorem chart_contractible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : OpenPartialHomeomorph X E) (s : Set X) (hs : s ⊆ c.source)
    (hne : s.Nonempty) (hc : Convex ℝ (c '' s)) : ContractibleSpace s := by
  let e : s ≃ₜ (c '' s) := c.homeomorphOfImageSubsetSource hs rfl
  let := hc.contractibleSpace (hne.image c)
  exact e.contractibleSpace

def retract (r : X → Y) (hr : ContinuousOn r (↑(iSup W) : Set X)) : Domain W ⟶ Y :=
  TopCat.ofHom ⟨fun z => r z.val,continuousOn_iff_continuous_domRestrict.mp hr⟩

theorem exists_edges (r : X → Y) (hr : ContinuousOn r (↑(iSup W) : Set X))
    (hid : ∀ y, r (f y) = y) (hW : ∀ j, ContractibleSpace ↥(W j)) (x : Cech.Class Y G) :
    ∃ (a : Edges W G) (ha : Cech.Closed a),
      Cech.classOf cov (FlatTrace.restrict f h a) (FlatTrace.closed f h a ha) = x := by
  have hi : along f h cov ≫ retract r hr = 𝟙 Y := by ext y; exact hid y
  obtain ⟨a,ha,_,he⟩ := lift (along f h cov) (W := patches W) h cov (covers W)
    (trivializing W hW) (retract r hr) hi x
  exact ⟨inflate W a,closed_inflate W a ha,he⟩

end
end KT3.FlatExtension
#print axioms KT3.FlatExtension.chart_contractible
#print axioms KT3.FlatExtension.exists_edges
