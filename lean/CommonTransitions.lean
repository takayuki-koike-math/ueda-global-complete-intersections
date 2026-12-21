import LaurentGerm

/-! # One neighborhood for the transition constants of all flat twists -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}

    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)

open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes

open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

open AnalyticGeometry.Adjunction
open Descent.Frame
variable {V W : Opens X} {x : X}

open ANNS.ChapterII.OrderedCech.Comparison

theorem same_edges (by' : A.Pure (q+1))
    {j k : J} {p : Y} (hj : p ∈ O j) (hk : p ∈ O k) :
    ∀ᶠ y in 𝓝 p, ∀ e : Edges O Torus, transition e j k p = transition e j k y := by
  let := by'.charted
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace (H (q+1)) Y
  let b := ![j,k]
  let V := meet O b
  have hp : p ∈ V := by
    intro t
    fin_cases t
    · exact hj
    exact hk
  let S := connectedComponentIn (V : Set Y) p
  have hm : p ∈ S := mem_connectedComponentIn hp
  have hu : S ⊆ (V : Set Y) := connectedComponentIn_subset _ _
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  let f : S → V := fun z => ⟨_,hu z.property⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  filter_upwards [V.isOpen.connectedComponentIn.mem_nhds hm] with y hy e
  have he : IsLocallyConstant (e b).val := (e b).property
  have eq := (he.comp_continuous hf).apply_eq_of_preconnectedSpace ⟨_,hm⟩ ⟨_,hy⟩
  have h' (z : S) : Transition.value e j k z.val = (e b).val (f z) := by
    have h : z.val ∈ meet O b := hu z.property
    rw [Transition.value,dite_eq_left h]
  simp only [Function.comp_apply] at eq
  rw [← h' ⟨_,hm⟩,← h' ⟨_,hy⟩] at eq
  exact congrArg UedaEstimate.point eq

include hi in
theorem ambient_edges (by' : A.Pure (q+1))
    {j k : J} {p : Y} (hj : p ∈ O j) (hk : p ∈ O k) :
    ∀ᶠ x in 𝓝 (show X from i.val.base p), ∀ y, i.val.base y = x →
      ∀ e : Edges O Torus, transition e j k p = transition e j k y := by
  obtain ⟨S,hs,ho,hp⟩ := mem_nhds_iff.mp (same_edges by' hj hk)
  have h : i.val.base p ∈ (i.val.base '' Sᶜ)ᶜ := by
    rintro ⟨y,hy,he⟩
    exact hy ((hi.closed.injective he).symm ▸ hp)
  filter_upwards [(hi.closed.isClosedMap _ ho.isClosed_compl).isOpen_compl.mem_nhds h]
    with x hx y he
  exact hs (show y ∈ S from by by_contra hn; exact hx ⟨y,hn,he⟩)

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.same_edges
#print axioms KT3.SerreRestriction.StepTwo.ambient_edges
