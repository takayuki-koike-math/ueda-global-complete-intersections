import LinearSeparation
import CIOverlapType

/-! # From all orders to exact equality on an ambient neighborhood -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open QuotientCoherence KT3.IdealSequence KT3.Jet

theorem vanishes_of_orders {g : X → ℂ}
    (h : ∀ m : ℕ, IdealOrder i (i.val.base p) (m+2) g) :
    ∀ᶠ x in 𝓝 (show X from i.val.base p), g x = 0 := by
  obtain ⟨T,hx,s,hs,_⟩ := h 0
  have eq : germAt AX.object hx s = germAt AX.object hx 0 := by
    apply VanishingPull.separated_at AX.modeled (Set.mem_range_self (f := i.val.base) p)
    intro m
    obtain ⟨V,hv,t,ht,hm⟩ := h m
    have he := (germ_equal hx hv s t).mpr (hs.symm.trans ht)
    rw [map_zero,sub_zero,he]
    exact hm
  filter_upwards [hs.trans ((germ_equal hx hx s 0).mp eq),T.isOpen.eventually_mem hx] with x hg ht
  exact hg.trans ((Atlas.extend_eq (A := AX) (W := T) 0 ⟨x,ht⟩).trans
    ((Atlas.value (A := AX) (W := T) 0 ⟨x,ht⟩).symm.trans (map_zero _)))

namespace Cover
variable (P : Cover D n U) {u : J → X → H r}

def Exact (u : J → X → H r) : Prop :=
  P.FixedFrame u ∧ ∀ j k p, p ∈ U j → p ∈ U k →
    ∀ᶠ x in 𝓝 (i.val.base p), u j x = transition P.N j k p • u k x

theorem exact_of_orders (h : ∀ m : ℕ, P.AmbientType (m+1) u) : P.Exact u := by
  refine ⟨(h 0).1,?_⟩
  intro j k p hj hk
  have ht := eventually_all.mpr (fun a => vanishes_of_orders
    (fun m => (h m).2 j k p hj hk a))
  filter_upwards [ht] with x hx
  exact funext fun a => (sub_eq_zero.mp (hx a)).symm

theorem exact_of_types (hi : ClosedEmbedding.Presentation i) {v : System J (Fin r) Y}
    (hv : ∀ m, OfType A P.changes.coordinates m v) :
    P.Exact (P.toAmbient v) :=
  P.exact_of_orders (fun m => P.to_ambient_type hi ((ideal_type_iff P.changes.hol).mpr (hv m)))

end Cover

end
end KT3.CI
#print axioms KT3.CI.vanishes_of_orders
#print axioms KT3.CI.Cover.exact_of_orders
#print axioms KT3.CI.Cover.exact_of_types
