import RotatedReading
import PanelLaurentSequence
import TwistedEstimate
import PoleTwistedNumerator
import PoleNumeratorDegree

/-! # From the local adapted data to the Laurent sequence -/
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

structure AtlasData (Ω : Set X) where
  G : Data J X Y
  I : Type
  L : I → Local hi gx s b m gy v w G
  cover : ∀ x ∈ Ω, ∃ r, x ∈ (PoleChart.chosen bx (L r).j).source ∧
    PoleChart.chosen bx (L r).j x ∈ (L r).D.U

variable {hi gx s b m gy v w}
    {C : NormalCover hi gx by'} (P : Panels C gy)
    {t : ℝ} (ht : 0 < t) (hr : t < P.radius)
    (hx : gx.Kahler) {V : Type} [AddCommGroup V] [Module ℂ V]
    (lift : V →ₗ[ℂ] HolOne bx) (u : V)

open ANNS.ChartTangentMaps

def localNumerator {G : Data J X Y} (L : Local hi gx s b m gy v (lift u) G)
    (ha : (dualPresentation (idealBundle hi bx by')).dbar ⊤ (q+1+1) q a =
      (AntiParameter.ofKahler (idealBundle hi bx by') gx hx lift).wedge (q+1+1) q u a) :
    letI := bx.charted
    L.D.Numerator (-(coordinate (PoleChart.chosen bx L.j) (mixed bx (lift u)))) (2*(q+1)) := by
  let := bx.charted
  have hn : ContDiffOn ℝ ∞ (PoleChart.numerator hi L.R L.j a) (PoleChart.T L.R L.j) :=
    pullLocal_smooth _ _ (PoleChart.openT L.R L.j) (PoleChart.smooth L.R L.j)
      (fun _ h => (L.R.poleDisplay hi).to_domain h.2)
  exact {
    N := PoleChart.numerator hi L.R L.j a
    smooth := hn.mono L.sub
    closed := fun z hz => PoleChart.twisted_numerator hi gx L.R L.j a hx lift u ha
      (L.sub (L.D.sub hz))
    maximal := by
      intro z hz
      rw [L.coords z hz]
      exact PoleChart.numerator_full hi L.R L.j a (L.sub (L.D.sub hz)) }

def AtlasData.input (hb : ∀ j, LocalRate s j (b j))
    (D : AtlasData hi gx s b m gy v (lift u) (P.innerTube ht hr).Ω)
    (ha : (dualPresentation (idealBundle hi bx by')).dbar ⊤ (q+1+1) q a =
      (AntiParameter.ofKahler (idealBundle hi bx by') gx hx lift).wedge (q+1+1) q u a) :
    P.Input ht hr v a := by
  let := bx.charted
  let := bx.real ∞
  let N := fun r => localNumerator a hx lift u (D.L r) ha
  exact {
    m := D.G.multiplier s b m
    I := ULift.{1} D.I
    L := fun r => (D.L r.down).sheet hb (N r.down)
    cover := by
      intro x h
      obtain ⟨r,hr'⟩ := D.cover x h
      exact ⟨⟨r⟩,hr'⟩
    read := fun r => (D.L r.down).read a hb (N r.down) rfl }

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.localNumerator
#print axioms KT3.SerreRestriction.StepTwo.AtlasData.input
