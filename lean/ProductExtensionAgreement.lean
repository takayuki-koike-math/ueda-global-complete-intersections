import ProductExtension

/-! # Agreement of the extended frame factors on genuine overlaps -/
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

open Asymptotics

open KT3.Primitive
variable {n : ℕ} {N : Edges O Torus}

namespace ProductCover
variable (P : ProductCover i O n)
open DivisorSystem

namespace Extension
variable {P} {V : J → Set Y} (E : P.Extension V)

theorem base_eq (j k : J) (p : Y) (_hj : p ∈ O j) (_hk : p ∈ O k) :
    E.changes.base j k p =ᶠ[𝓝 0] P.projectBase k ∘ P.ray j p :=
  EventuallyEq.rfl

theorem factor_eq (j k : J) (p : Y) (hj : p ∈ O j) (hk : p ∈ O k) :
    E.changes.L j k p =ᶠ[𝓝 0] P.factor j k ∘ P.ray j p := by
  have hu := (P.trace j p).mpr hj
  have hv := (P.trace k p).mpr hk
  have he := E.contains j p (subset_closure hj)
  have ht : Tendsto (P.ray j p) (𝓝 0) (𝓝 (show X from i.val.base p)) := by
    rw [← P.ray_zero hj]
    exact (P.ray_cont hj).tendsto
  have hd : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → E.ratio j k (P.ray j p w) =
      P.factor j k (P.ray j p w) := by
    filter_upwards [P.ray_coords hj,ht.eventually ((P.W j).isOpen.eventually_mem hu),
      ht.eventually ((E.larger j).isOpen.eventually_mem he),
      ht.eventually (op_eq (P.frame j) (P.frame k) hu hv),
      ht.eventually (op_eq (E.frame j) (P.frame k) he hv)] with w hw h₀ h₁ h₂ h₃
    intro hn
    have ha : Atlas.extend (eqn (P.frame j)) (P.ray j p w) = w :=
      (P.last j _ h₀).trans (congrArg Prod.snd hw)
    have hb := (E.agrees j _ h₁ h₀).trans ha
    apply mul_right_cancel₀ hn
    exact (congrArg (E.ratio j k (P.ray j p w) * ·) hb.symm).trans
      ((h₃.symm.trans h₂).trans (congrArg (P.factor j k (P.ray j p w) * ·) ha))
  have hc : AX.Good (P.factor j k) (i.val.base p) := Atlas.extend_good
    (A := AX) (W := P.W j ⊓ P.W k) _ ⟨hu,hv⟩
  have hz : E.ratio j k (i.val.base p) = P.factor j k (i.val.base p) := by
    have ht' := ht.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    apply tendsto_nhds_unique_of_eventuallyEq
      ((E.ratio_good he hv).continuousAt.tendsto.comp ht') (hc.continuousAt.tendsto.comp ht')
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hn
    exact hw hn
  change E.ratio j k ∘ P.ray j p =ᶠ[𝓝 0] _
  filter_upwards [hd] with w hw
  by_cases hn : w = 0
  · rw [Function.comp_apply,Function.comp_apply,hn,P.ray_zero hj]
    exact hz
  exact hw hn

end Extension
end ProductCover
end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Extension.base_eq
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Extension.factor_eq
