import CIOverlapNeighborhood

/-! # Finite inverse equations on actual open neighborhoods in the ambient manifold -/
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

namespace Cover
variable (P : Cover D n U)


def AmbientStages (F : Coefficients U (Fin r)) : Prop :=
  ∀ m, ∃ (u : J → X → H r) (W : J → Opens X),
    P.AmbientType (m+1) u ∧ (∀ j, W j ≤ D.G (P.g j)) ∧
    (∀ j p, i.val.base p ∈ W j ↔ p ∈ U j) ∧
    (∀ j x, x ∈ W j → AX.Good (u j) x ∧ (u j x = 0 ↔ x ∈ Set.range i.val.base) ∧
      ((P.chart j).toProd x).1 ∈ U j ∧
      truncated F m j ((P.chart j).toProd x).1 (u j x) = D.w (P.g j) x ∧
      (m = 0 → u j x = D.w (P.g j) x)) ∧
    ∀ d, m ≤ d → ∀ v, P.AmbientType (d+1) v → ∀ j p, p ∈ U j → ∀ a,
      IdealOrder i (i.val.base p) (m+2) (fun x => u j x a - v j x a)

theorem ambient_stages (hi : ClosedEmbedding.Presentation i)
    {F : Coefficients U (Fin r)} (h : IdealStages A P.changes.coordinates F) :
    P.AmbientStages F := by
  intro m
  obtain ⟨v,hv,ht,he⟩ := h m
  have hu := P.to_ambient_type hi ht
  obtain ⟨G,hG,hGe,hGu⟩ := P.defining_neighborhood hi hu.1
  let u := P.toAmbient v
  let S (j : J) := {x : X | x ∈ G j ∧ ((P.chart j).toProd x).1 ∈ U j ∧
    truncated F m j ((P.chart j).toProd x).1 (u j x) = D.w (P.g j) x}
  refine ⟨u,fun j => ⟨interior (S j),isOpen_interior⟩,hu,
    fun j _ hx => hG j (interior_subset hx).1,?_,?_,?_⟩
  · intro j p
    refine ⟨fun hx => (hGe j p).mp (interior_subset hx).1,?_⟩
    intro hp
    obtain ⟨B,ho,hb,hB⟩ := hv.2 j
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(G j).isOpen.eventually_mem ((hGe j p).mpr hp),
      ((P.chart j).to_tendsto hp).eventually (ho.eventually_mem ((hb p).mpr hp)),
      P.normal j p hp] with x hx h' h''
    exact ⟨hx,(hB _ h').2.1,(hB _ h').2.2.2.1.trans h''⟩
  · intro j x hx
    obtain ⟨hg,hy,hz⟩ := (show x ∈ S j from interior_subset hx)
    refine ⟨(hGu j x hg).1,(hGu j x hg).2,hy,hz,?_⟩
    intro hm
    rw [hm,empty_sum] at hz
    exact hz
  · intro d hd b hb j p hp a
    have hs := he d hd _ (P.to_local_type hi hb) j p hp
    obtain ⟨W,hw,s,eq,hW⟩ := ((P.chart j).push_ideal hi hp (m+2) _).mp hs a
    refine ⟨W,hw,s,EventuallyEq.trans ?_ eq,hW⟩
    filter_upwards [(P.chart j).from_to hp] with x hx
    change u j x a - b j x a = u j x a - b j ((P.chart j).fromProd ((P.chart j).toProd x)) a
    rw [hx]


end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.ambient_stages
