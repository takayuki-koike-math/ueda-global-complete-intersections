import AmbientQuotient
import IdealSubmersion
import PrescribedPatch

/-! # Construct the holomorphic germs needed by the metric tube argument -/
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
variable [CompactSpace X]
variable (D : DivisorSystem i O)
variable (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) (r : X)

include hi in
theorem germ (ord : D.OrderOne F) (p : Y) (a : Finset J) (ha : a.Nonempty)
    (hm : ∀ l ∈ a, i.val.base p ∈ D.W l) :
    Nonempty (Germ bx by' i F p a D.base D.w) := by
  let := bx.charted
  let := bx.real ∞
  obtain ⟨k,hk⟩ := ha
  obtain ⟨R,hr,_,he⟩ := ResidueStalks.Patch.prescribed_at hi bx by' p (hm k hk) (D.frame k)
  obtain ⟨j,hj⟩ := (centers bx).modelCover.covers (show X from i.val.base p)
  have hd : i.val.base p ∈ domain R j := ⟨hj,hr⟩
  let s := PoleChart.chosen bx j
  let b := bx.coord R.q
  let x : X := i.val.base p
  let good := fun (z : X) (l : ↥a) => z ∈ D.W l ∧
    ∀ y, i.val.base y = z → ∀ e : Edges O Torus, transition e l k p = transition e l k y
  have hg : ∀ᶠ z in 𝓝 x, ∀ l : ↥a, good z l := by
    apply Filter.eventually_all.mpr
    intro l
    exact ((D.W l).isOpen.eventually_mem (hm l l.property)).and
      (ambient_edges hi by' (D.trace l p (hm l l.property)) (D.trace k p (hm k hk)))
  let U := {y | s.symm y ∈ b.source ∧ Atlas.extend (eqn R.a) (s.symm y) = D.w k (s.symm y) ∧
    ∀ l : ↥a, good (s.symm y) l}
  have hn : U ∈ 𝓝 (s x) := (s.tendsto_symm hj).eventually
    ((b.open_source.eventually_mem (R.sourceX hr)).and (he.and hg))
  let idx := fun l => if l ∈ a then l else k
  have idx_active (l : J) : idx l ∈ a := by unfold idx; split <;> assumption
  have idx_eq (l : J) (h : l ∈ a) : idx l = l := ite_eq_left h
  have h' (y) (hy : y ∈ U) (l) (hl : l ∈ a) := hy.2.2 ⟨l,hl⟩
  refine ⟨{
    j₀ := j, R := R, mem := hd, k := k, active := hk, U := U, nbhd := hn
    base := D.baseAt bx R.q
    baseHol := fun l hl y hy => D.holBase bx R.q by' hy.1 (h' y hy l hl).1
    w := fun l => D.wAt bx R.q (idx l)
    eqn := fun l y hy => D.holW bx R.q hy.1 (h' y hy _ (idx_active l)).1
    ratio := fun l => D.ratioAt bx R.q k (idx l)
    ratioHol := fun l y hy => D.holRatio bx R.q hy.1 (h' y hy k hk).1
      (h' y hy _ (idx_active l)).1
    ratioEq := ?_
    quotient := D.quotient bx R.q F p k
    quotientHol := fun u l hl y hy => D.quotient_at (by' := by') hi bx R.q ord p u hy.1
      (h' y hy l hl).1 (h' y hy k hk).1 (h' y hy l hl).2
    glue := ?_
    read_base := fun l _ _ hy => congrArg (D.base l) (b.left_inv hy.1).symm
    read_w := ?_
    denom := ?_
    transverse := ?_ }⟩
  · intro l y hy
    rw [idx_eq k hk]
    exact D.ratio_eq bx R.q hy.1 (h' y hy k hk).1 (h' y hy _ (idx_active l)).1
  · intro u l hl y hy hz
    rw [idx_eq k hk,idx_eq l hl]
    exact D.glue_at hi bx R.q F p u k hy.1 (h' y hy l hl).1 hz
  · intro l hl y hy
    rw [idx_eq l hl]
    exact (D.readW bx R.q l hy.1).symm
  · intro y hy
    rw [idx_eq k hk]
    exact (D.readW bx R.q k hy.1).trans hy.2.1.symm
  · intro l hl
    rw [idx_eq l hl]
    exact transverse_frame hi R j hd (D.frame l) (hm l hl)

def equations (hi : ClosedEmbedding.Presentation i) (ord : D.OrderOne F) :
    Equations bx by' i F where
  W j := D.W j
  base := D.base
  w := D.w
  op j := (D.W j).isOpen
  cover := D.cover
  trace := D.trace
  maps := D.maps
  zero j _ hx := eqn_zero_iff hi (D.frame j) hx
  germs := D.germ hi bx by' ord

end DivisorSystem
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.germ
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.equations
