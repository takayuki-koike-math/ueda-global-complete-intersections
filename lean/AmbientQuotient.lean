import DivisorSystem
import CommonTransitions

/-! # Holomorphic Laurent quotients from the ambient overlap estimate -/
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

namespace DivisorSystem
variable (D : DivisorSystem i O)
variable (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) (r : X)

def quotient (F : LaurentFamily A O Q) (p : Y) (k : J) (u : Q) (j : J) :=
  LaurentDivide.quotient (F.difference u j k p (D.baseAt bx r) (D.wAt bx r)) (D.wAt bx r j)

include hi by' in
theorem quotient_at (ord : D.OrderOne F) (p : Y) (u : Q) {j k : J}
    (hx : x ∈ (bx.coord r).source) (hj : x ∈ D.W j) (hk : x ∈ D.W k)
    (he : ∀ y, i.val.base y = x → ∀ e : Edges O Torus, transition e j k p = transition e j k y) :
    AnalyticAt ℂ (D.quotient bx r F p k u j) (bx.coord r x) := by
  have hm (l : J) (hl : x ∈ D.W l) : D.baseAt bx r l (bx.coord r x) ∈ O l := by
    rw [baseAt, Function.comp_apply, (bx.coord r).left_inv hx]
    exact D.maps l x hl
  apply F.quotientHol u j k p (D.baseAt bx r) (D.wAt bx r)
    (D.holBase bx r by' hx hj) (D.holBase bx r by' hx hk)
    (hm j hj) (hm k hk) (D.holW bx r hx hj) (D.holW bx r hx hk)
  · filter_upwards [((bx.coord r).tendsto_symm hx).eventually ((D.W j).isOpen.eventually_mem hj),
      ((bx.coord r).tendsto_symm hx).eventually ((D.W k).isOpen.eventually_mem hk)]
      with z hj' hk' hn h
    exact hn ((eqn_zero_iff hi (D.frame j) hj').mpr ((eqn_zero_iff hi (D.frame k) hk').mp h))
  · intro hz
    rw [D.readW bx r j hx] at hz
    obtain ⟨y,hy⟩ := (eqn_zero_iff hi (D.frame j) hj).mp hz
    have ht : Tendsto (bx.coord r).symm
        (𝓝[{z | D.wAt bx r j z ≠ 0}] (bx.coord r x))
        (𝓝[{z | D.w j z ≠ 0}] (show X from i.val.base y)) := by
      rw [hy]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨((bx.coord r).tendsto_symm hx).mono_left nhdsWithin_le_nhds,
          self_mem_nhdsWithin⟩
    unfold LaurentFamily.difference
    rw [he y hy (F.edge u)]
    exact (ord u j k y (hy.symm ▸ hj) (hy.symm ▸ hk)).comp_tendsto ht

include hi in
theorem glue_at (F : LaurentFamily A O Q) (p : Y) (u : Q) (k : J) {j : J}
    (hx : x ∈ (bx.coord r).source) (hj : x ∈ D.W j)
    (hn : x ∉ range (i.val.base : Y → X)) :
    F.difference u j k p (D.baseAt bx r) (D.wAt bx r) (bx.coord r x) =
      D.wAt bx r j (bx.coord r x) * D.quotient bx r F p k u j (bx.coord r x) := by
  apply LaurentDivide.eq
  rw [D.readW bx r j hx]
  exact eqn_ne hi (D.frame j) hj hn

end DivisorSystem
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.quotient_at
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.glue_at
