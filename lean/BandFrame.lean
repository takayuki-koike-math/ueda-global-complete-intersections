import AdaptedBand
import AxisConnectionCylinder
import AxisConnection

/-! # The actual chart on a cylinder before phase normalization -/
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
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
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
variable [T2Space Y] {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

variable [Fintype J] [SecondCountableTopology X]
    {hi gx} {gy : Fundamental.Metric by'} {V : Submodule ℂ (Space gy)}
    (lift : V →ₗ[ℂ] HolOne bx) (E : Equations bx by' i F) (p : Y)
variable {lift E p}
namespace Prepared
variable (D : Prepared hi gx gy lift E p) (s : ∀ n, F.Example n)
    (b : J → ℕ → ℂ) (m : ℕ) (v : Space gy) (u : V)

def ε (l : J) (x : X) : ℂ := by
  let := bx.charted
  exact b l m * (transition (F.edge (s m).q) l D.C.k p)⁻¹ *
    (D.frame v u).ε (PoleChart.chosen bx D.C.j₀ x)

def χ (hi : ClosedEmbedding.Presentation i) (E : Equations bx by' i F) : J → X → ℝ := by
  let := bx.charted
  exact (E.partition (hi := hi)).χ

def patch : Local hi gx s b m gy v (lift u)
    ⟨Finset.univ,χ hi E,E.base,E.w,D.ε s b m v u⟩ := by
  let := bx.charted
  refine ⟨D.C.j₀,D.C.R,D.data,D.target,fun _ hz => ⟨fun h => h.2,fun h => ⟨hz,h⟩⟩,
    ?_,fun _ _ => rfl,D.frame v u,Finset.subset_univ _,fun z hz l _ hl =>
      (D.fixed z hz.1).2.1 l hl,fun _ _ _ _ => rfl,fun z hz l hl =>
      D.C.read_base l hl z (D.sub hz.1),?_,?_⟩
  · intro z hz
    change D.C.w (D.idx D.C.k) _ = _
    rw [D.idx_of D.C.active]
    exact D.C.denom _ (D.sub hz.1)
  · intro z hz l hl
    change _ = D.C.w (D.idx l) _
    rw [D.idx_of hl]
    exact D.C.read_w _ hl _ (D.sub hz.1)
  · intro z hz l hl
    exact congrArg (fun y => b l m * (transition (F.edge (s m).q) l D.C.k p)⁻¹ *
      (D.frame v u).ε y) ((PoleChart.chosen bx D.C.j₀).right_inv (D.target hz.1).1)

theorem cylindrical : InCylinder (D.patch s b m v u) := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  let c := PoleChart.chosen bx D.C.j₀
  let d := by'.coord p
  refine ⟨D.B.r,D.B.le,?_⟩
  intro x hx hz
  have hx' := D.B.from_chart hx hz
  refine ⟨hx'.1,?_,?_⟩
  · intro y hy hπ
    have hm : y ∈ D.B.region := ⟨hy,hπ.symm ▸ hx'.2⟩
    exact ⟨(D.B.chart hm).1,_,hm,rfl⟩
  · intro l hl
    obtain ⟨z,hz,he⟩ := hx'.2
    rw [← he]
    refine ⟨p,D.B.base,D.B.op,D.B.conn,by'.mem p,d.map_target (D.B.target hz),D.B.center,
      ?_,?_⟩
    · change d (d.symm z) ∈ D.B.base
      rwa [d.right_inv (D.B.target hz)]
    · intro a ha
      let y := d.symm a
      have hy : i.val.base y ∈ D.B.region := by
        refine ⟨((metricTube hi gx by').radius_image y).trans_lt D.B.pos,?_⟩
        rw [projection_image]
        exact ⟨a,ha,rfl⟩
      exact ⟨D.B.target ha,D.B.shared a ha l hl,D.B.shared a ha _ D.C.active,
        (D.B.chart hy).1,_,hy,rfl⟩

end Prepared

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Prepared.patch
#print axioms KT3.SerreRestriction.StepTwo.Prepared.cylindrical
