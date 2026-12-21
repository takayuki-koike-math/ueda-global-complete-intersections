import ScalarSubmersion
import LaurentGerm

/-! # Transverse coordinates from an ideal frame in a moving integration chart -/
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
    [CompactSpace X] [T2Space X]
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

include hi in
omit [CompactSpace X] [T2Space X] in
theorem chart_grad (a : Descent.Frame (sheaf i) W)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) {p : Y}
    (hp : i.val.base p ∈ W) {r : X} (hr : i.val.base p ∈ (bx.coord r).source) :
    fderiv ℂ (Atlas.extend (eqn a) ∘ (bx.coord r).symm) (bx.coord r (i.val.base p)) ≠ 0 := by
  intro h
  apply grad_ne hi bx by' p hp a
  ext v
  rw [grad_change bx (Atlas.extend_good (eqn a) hp) (bx.mem _) hr]
  change (fderiv ℂ (Atlas.extend (eqn a) ∘ (bx.coord r).symm)
    (bx.coord r (i.val.base p))) _ = 0
  rw [h]
  rfl

include hi in
omit [T2Space X] in
theorem transverse_frame (R : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    {p : Y} (hm : i.val.base p ∈ domain R j)
    (a : Descent.Frame (sheaf i) W) (hp : i.val.base p ∈ W) :
    ∃ c : OpenPartialHomeomorph (H (q+1+1)) (PolydiscSpace (q+1) × ℂ),
      PoleChart.chosen bx j (i.val.base p) ∈ c.source ∧
      AnalyticOnNhd ℂ (PoleChart.φ R j ∘ c.symm) c.target ∧
      ∀ z ∈ c.source, (Atlas.extend (eqn a) ∘ (bx.coord R.q).symm)
        (PoleChart.φ R j z) = (c z).2 := by
  let x : X := i.val.base p
  let b := bx.coord R.q
  let s := PoleChart.chosen bx j
  have hx : x ∈ b.source := R.sourceX hm.2
  have hs : x ∈ s.source := hm.1
  let w := Atlas.extend (eqn a) ∘ b.symm
  have ha : AnalyticAt ℂ w (b x) :=
    (Atlas.good_iff (bx.admitted R.q) hx).mp (Atlas.extend_good (eqn a) hp)
  have hz : w (b x) = 0 := by
    unfold w
    rw [Function.comp_apply,b.left_inv hx]
    exact IdealSequence.zero p hp a
  obtain ⟨e,he,-,-,-,hg,hl⟩ := scalar_chart ha hz
    (chart_grad hi a bx by' hp hx) (b.open_target.mem_nhds (b.map_source hx))
  let c := (s.symm.trans b).trans e
  have h₁ : s.symm (s x) ∈ b.source := by rwa [s.left_inv hs]
  have h₂ : b (s.symm (s x)) ∈ e.source := by rwa [s.left_inv hs]
  refine ⟨c,⟨⟨s.map_source hs,h₁⟩,h₂⟩,?_,fun z _ => (hl _).symm⟩
  intro z hz'
  refine (hg _ hz'.1).congr ?_
  filter_upwards [c.open_target.mem_nhds hz'] with y hy
  exact ((s.symm.trans b).right_inv (show e.symm y ∈ (s.symm.trans b).target from hy.2)).symm

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.chart_grad
#print axioms KT3.SerreRestriction.StepTwo.transverse_frame
