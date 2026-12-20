import PanelLaurentCover
import RotatedParallel

/-! # A partition of unity times the actual normalized Laurent polynomials -/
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
set_option maxHeartbeats 2500000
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
variable [SecondCountableTopology X] [T2Space Y]
    {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (m : ℕ) (gy : Fundamental.Metric by') (v : Space gy) (w : HolOne bx)
    (a : PoleForm hi bx by')

namespace StepTwo

/-- Values away from the support of a weight can be assigned arbitrarily. -/
structure Data (J X Y : Type) where
  support : Finset J
  χ : J → X → ℝ
  base : J → X → Y
  eqn : J → X → ℂ
  ε : J → X → ℂ

def Data.multiplier (G : Data J X Y) (x : X) :=
  ∑ j ∈ G.support, (G.χ j x : ℂ) *
    (rotatedQ s (b j) j m (G.base j x) (G.eqn j x) * G.ε j x)


structure Local (G : Data J X Y) where
  j : chartIndex bx
  R : ResidueStalks.Patch i bx by'
  D : AdaptedLaurent F (H (q+1+1))
  sub : D.U ⊆ PoleChart.T R j
  regular : ∀ z ∈ D.U, z ∈ D.V ↔ (PoleChart.chosen bx j).symm z ∉
    Set.range (i.val.base : Y → X)
  eqn : ∀ z ∈ D.V, D.w D.k (D.z z) = PoleChart.denom R j z
  coords : ∀ z ∈ D.V, List.ofFn (chartOne (fderiv ℝ D.z z)) =
    List.ofFn (chartOne (fderiv ℝ (PoleChart.φ R j) z))
  frame : letI := bx.charted
          TubeFrame D.U (coordinate (PoleChart.chosen bx j) (Projected.connection hi gx gy v))
            (-(coordinate (PoleChart.chosen bx j) (mixed bx w)))
  active : D.active ⊆ G.support
  off : ∀ z ∈ D.V, ∀ k ∈ G.support, k ∉ D.active →
    G.χ k ((PoleChart.chosen bx j).symm z) = 0
  weight : ∀ z ∈ D.V, ∀ k ∈ D.active, G.χ k ((PoleChart.chosen bx j).symm z) = D.χ k z
  base : ∀ z ∈ D.V, ∀ k ∈ D.active, G.base k ((PoleChart.chosen bx j).symm z) = D.base k (D.z z)
  normal : ∀ z ∈ D.V, ∀ k ∈ D.active, G.eqn k ((PoleChart.chosen bx j).symm z) = D.w k (D.z z)
  change : letI := bx.charted
           ∀ z ∈ D.V, ∀ k ∈ D.active, G.ε k ((PoleChart.chosen bx j).symm z) =
             b k m * (transition (F.edge (s m).q) k D.k D.origin)⁻¹ * frame.ε z

namespace Local
variable {hi gx s b m gy v w} {G : Data J X Y}
  (L : Local hi gx s b m gy v w G)

def sheet (hb : ∀ j, LocalRate s j (b j))
    (N : letI := bx.charted
         L.D.Numerator (-(coordinate (PoleChart.chosen bx L.j) (mixed bx w))) (2*(q+1))) :
    Panels.Sheet hi gx gy v := by
  let := bx.charted
  let := bx.real ∞
  exact ⟨L.j,L.D.patch s b hb m L.frame N,fun _ hz => (L.sub hz).1,L.regular⟩

def read (hb : ∀ j, LocalRate s j (b j))
    (N : letI := bx.charted
         L.D.Numerator (-(coordinate (PoleChart.chosen bx L.j) (mixed bx w))) (2*(q+1)))
    (e : letI := bx.charted; N.N = PoleChart.numerator hi L.R L.j a) :
    PoleChart.Reads (L.sheet hb N) a (G.multiplier s b m) := by
  let := bx.charted
  let := bx.real ∞
  let P := L.D.patch s b hb m L.frame N
  refine ⟨L.R,?_,?_,?_⟩
  · intro z hz
    refine ⟨L.sub (L.D.sub hz),?_⟩
    change PoleChart.denom L.R L.j z ≠ 0
    rw [← L.eqn z hz]
    exact L.D.away _ z hz
  · intro z hz
    change (L.D.w L.D.k (L.D.z z))⁻¹ • N.N z = PoleChart.value hi L.R L.j a z
    rw [L.eqn z hz,e]
    rfl
  · intro z hz
    change G.multiplier s b m ((PoleChart.chosen bx L.j).symm z) =
      ∑ k ∈ L.D.active, (L.D.χ k z : ℂ) *
        ((P.gauge.t k)⁻¹ * P.value k z * P.gauge.T.ε z)
    unfold Data.multiplier
    rw [← Finset.sum_subset L.active (by
      intro k hk h
      rw [L.off z hz k hk h,Complex.ofReal_zero,zero_mul])]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [L.weight z hz k hk,L.base z hz k hk,L.normal z hz k hk,L.change z hz k hk,
      ← L.D.patch_q s b hb m L.frame N k z]
    refine congrArg (fun x : ℂ => (L.D.χ k z : ℂ) * x) ?_
    have h := P.gauge.coefficient k z (P.value k z)
    rw [P.gauge.eval] at h
    exact h

end Local
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Local.sheet
#print axioms KT3.SerreRestriction.StepTwo.Local.read
