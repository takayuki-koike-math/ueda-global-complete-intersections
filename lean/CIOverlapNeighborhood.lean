import CIOverlapType
import JetVectorNeighborhood
import JetVectorInverse

/-! # A normalized ambient system defines the embedded submanifold on open sets -/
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


variable {u : J → X → H r} (hi : ClosedEmbedding.Presentation i)

theorem defines (hu : P.FixedFrame u) (hj : p ∈ U j) :
    ∀ᶠ x in 𝓝 (show X from i.val.base p), u j x = 0 → x ∈ Set.range i.val.base := by
  let B := P.chart j
  have ht := B.localize_tangent (P.fixed_iff.mp hu j)
  obtain ⟨v,hv,he⟩ := inverse_patch ht
  have hg := patch_identity hv ht hj (fun y hy => (he y hy).mono fun _ h => h.2)
  filter_upwards [(B.to_tendsto hj).eventually hg,B.from_to hj,
    (B.to_tendsto hj).eventually (continuousAt_fst.eventually ((U j).isOpen.eventually_mem hj))]
      with x hx he' hx' hz
  change v (B.toProd x).1 (u j (B.fromProd (B.toProd x))) = (B.toProd x).2 at hx
  rw [he',hz,(hv _ hx').2.1] at hx
  exact ⟨(B.toProd x).1,(B.from_zero hx').symm.trans ((congrArg
    (fun z => B.fromProd ((B.toProd x).1,z)) hx).trans he')⟩

theorem surj (hu : P.FixedFrame u) (hj : p ∈ U j) :
    Function.Surjective (fderiv ℂ (u j ∘ (P.chart j).c.symm)
      ((P.chart j).c (i.val.base p))) := by
  rw [((P.fixed_iff.mp hu j p hj).2.2).fderiv]
  intro v
  refine ⟨(P.chart j).split.symm (0,v),?_⟩
  change ((P.chart j).split ((P.chart j).split.symm (0,v))).2 = v
  rw [(P.chart j).split.apply_symm_apply]

include hi in
theorem defining_neighborhood (hu : P.FixedFrame u) :
    ∃ W : J → Opens X, (∀ j, W j ≤ D.G (P.g j)) ∧
      (∀ j p, i.val.base p ∈ W j ↔ p ∈ U j) ∧
      ∀ j x, x ∈ W j → AX.Good (u j) x ∧ (u j x = 0 ↔ x ∈ Set.range i.val.base) := by
  let G (j : J) := {x : X | x ∈ D.G (P.g j) ∧ (∀ y, i.val.base y = x → y ∈ U j) ∧
    AX.Good (u j) x ∧ (u j x = 0 ↔ x ∈ Set.range i.val.base)}
  refine ⟨fun j => ⟨interior (G j),isOpen_interior⟩,fun _ _ h => (interior_subset h).1,
    fun j p => ⟨fun h => (interior_subset h).2.1 p rfl,fun hp => ?_⟩,
    fun _ _ h => (interior_subset h).2.2⟩
  have hind : Topology.IsInducing (show Y → X from i.val.base) := hi.closed.isInducing
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(D.G (P.g j)).isOpen.eventually_mem (P.sub j p hp),
    CoordinateChoice.on_branch hind ((U j).isOpen.eventually_mem hp),
    (hu j p hp).1.near,P.defines hu hp] with x hx hx' hg he
  refine ⟨hx,hx',hg,he,?_⟩
  rintro ⟨y,rfl⟩
  exact (hu j y (hx' y rfl)).2.1

end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.defines
#print axioms KT3.CI.Cover.surj
#print axioms KT3.CI.Cover.defining_neighborhood
