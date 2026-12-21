import AxisFrames

/-! # Normalizing the origin of each adapted chart independently -/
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


variable {hi gx s b m gy v w} {G G' : Data J X Y}
    (L : Local hi gx s b m gy v w G) (R : Local hi gx s b m gy v w G')


variable (P : BasePhase s m)

def Local.rotation : ℂ := by
  let := bx.charted
  exact P.u L.D.k L.D.origin /
    L.frame.ε (PoleChart.chosen bx L.j (i.val.base L.D.origin))

omit [SecondCountableTopology X] in
theorem Local.rotation_unit : ‖L.rotation P‖ = 1 := by
  let := bx.charted
  rw [rotation,norm_div,P.unit,TubeFrame.unit_ε,div_one]

def Data.turnBy (G : Data J X Y) (z : ℂ) : Data J X Y :=
  {G with ε := fun k x => z * G.ε k x}

def Local.normalize :
    Local hi gx s b m gy v w (G.turnBy (L.rotation P)) := by
  let := bx.charted
  refine ⟨L.j,L.R,L.D,L.sub,L.regular,L.eqn,L.coords,
    L.frame.rotate (L.rotation P) (L.rotation_unit P),
    L.active,L.off,L.weight,L.base,L.normal,?_⟩
  intro z hz k hk
  change L.rotation P * G.ε k ((PoleChart.chosen bx L.j).symm z) = _
  rw [L.change z hz k hk,TubeFrame.rotate_eval,mul_left_comm]

omit [SecondCountableTopology X] in
theorem Local.normalized : AtOrigin (L.normalize P) P := by
  let := bx.charted
  let z := PoleChart.chosen bx L.j (i.val.base L.D.origin)
  have hn : L.frame.ε z ≠ 0 := norm_ne_zero_iff.mp ((L.frame.unit_ε z).trans_ne one_ne_zero)
  change (L.frame.rotate (L.rotation P) (L.rotation_unit P)).ε z = _
  rw [TubeFrame.rotate_eval]
  exact div_mul_cancel₀ _ hn


variable (hi gx s b m gy v w)


structure RawAtlas (Ω : Set X) (T : Turns s m) where
  I : Type
  support : Finset J
  χ : J → X → ℝ
  base : J → X → Y
  eqn : J → X → ℂ
  ε : I → J → X → ℂ
  patch : ∀ r, Local hi gx s b m gy v w ⟨support,χ,base,eqn,ε r⟩
  cover : ∀ x ∈ Ω, ∃ r, x ∈ (PoleChart.chosen bx (patch r).j).source ∧
    PoleChart.chosen bx (patch r).j x ∈ (patch r).D.U
  window : ∀ r l k x, (patch r).carrier k x → (patch l).carrier k x →
    AxisWindow (patch r) (patch l) T k x

variable {hi gx s b m gy v w} {T : Turns s m} {Ω : Set X}


def RawAtlas.normalize (D : RawAtlas hi gx s b m gy v w Ω T) :
    AxisAtlas hi gx s b m gy v w Ω T P where
  I := D.I
  support := D.support
  χ := D.χ
  base := D.base
  eqn := D.eqn
  ε r k x := (D.patch r).rotation P * D.ε r k x
  patch r := (D.patch r).normalize P
  cover := D.cover
  origin r := (D.patch r).normalized P
  window := D.window

def RawAtlas.pointed (D : RawAtlas hi gx s b m gy v w Ω T)
    (r : J → ℂ) (form : ∀ j x, P.u j x = r j * Complex.exp (-T.log j x)) :
    PointedAtlas hi gx s b m gy v w Ω :=
  (D.normalize P).pointed r form

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Local.rotation_unit
#print axioms KT3.SerreRestriction.StepTwo.Local.normalized
#print axioms KT3.SerreRestriction.StepTwo.RawAtlas.normalize
#print axioms KT3.SerreRestriction.StepTwo.RawAtlas.pointed
