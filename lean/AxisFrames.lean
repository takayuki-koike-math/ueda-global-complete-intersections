import BaseRestriction
import PointedFrames
import PhaseAlignment

/-! # Recover pointed agreement from the frame on the zero section -/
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


variable (T : Turns s m)

def axisMap (p : Y) :=
  PoleChart.chosen bx L.j ∘ (i.val.base : Y → X) ∘ (by'.coord p).symm

/-- The local coordinate form of the pulled-back connection on a connected
slice. Neither a parallel identification nor any overlap phase is specified. -/
def Along (y : Y) : Prop :=
  letI := bx.charted
  let c := PoleChart.chosen bx L.j
  ∃ (p : Y) (V : Set (H (q+1))), IsOpen V ∧ _root_.IsPreconnected V ∧
    L.D.origin ∈ (by'.coord p).source ∧ y ∈ (by'.coord p).source ∧
    by'.coord p L.D.origin ∈ V ∧ by'.coord p y ∈ V ∧
    ContDiffOn ℝ ∞ (axisMap L p) V ∧ MapsTo (axisMap L p) V L.D.U ∧
    let g := fun z => -T.log L.D.k ((by'.coord p).symm z)
    ContDiffOn ℝ ∞ g V ∧ ∀ z ∈ V, dc g z =
      FormPullback.pullback (axisMap L p) (-coordinate c (mixed bx w) -
        coordinate c (Projected.connection hi gx gy v)) z

/-- Connected overlap reaching the divisor, with Čech transitions evaluated
on the components containing the reference points for both charts. -/
def AxisWindow (k : J) (x : X) : Prop :=
  let c := PoleChart.chosen bx L.j
  let d := PoleChart.chosen bx R.j
  let g := c.symm.trans d
  ∃ W, IsOpen W ∧ _root_.IsPreconnected W ∧ c x ∈ W ∧ W ⊆ L.D.U ∧ W ⊆ g.source ∧
    MapsTo g W R.D.U ∧ ∃ y : Y, i.val.base y ∈ c.source ∧ c (i.val.base y) ∈ W ∧
      y ∈ O k ∧ y ∈ O L.D.k ∧ y ∈ O R.D.k ∧
      transition (F.edge (s m).q) k L.D.k L.D.origin = transition (F.edge (s m).q) k L.D.k y ∧
      transition (F.edge (s m).q) k R.D.k R.D.origin = transition (F.edge (s m).q) k R.D.k y ∧
      Along L T y ∧ Along R T y

def AtOrigin (P : BasePhase s m) : Prop :=
  letI := bx.charted
  L.frame.ε (PoleChart.chosen bx L.j (i.val.base L.D.origin)) = P.u L.D.k L.D.origin

variable (P : BasePhase s m) (r : J → ℂ)
  (form : ∀ j x, P.u j x = r j * Complex.exp (-T.log j x))

include form in
omit [SecondCountableTopology X] in
theorem at_axis (ho : AtOrigin L P) {y : Y} (h : Along L T y) :
    letI := bx.charted
    L.frame.ε (PoleChart.chosen bx L.j (i.val.base y)) = P.u L.D.k y := by
  let := bx.charted
  obtain ⟨p,V,hV,hc,hx,hy,hx',hy',hs,hm,hg,hd⟩ := h
  let g := fun z => -T.log L.D.k ((by'.coord p).symm z)
  have ht : L.frame.ε (axisMap L p (by'.coord p L.D.origin)) =
      r L.D.k * Complex.exp (g (by'.coord p L.D.origin)) := by
    simp only [axisMap,g,Function.comp_apply,(by'.coord p).left_inv hx]
    exact ho.trans (form _ _)
  have hk := L.frame.agree_along L.D.ho hV hc hs hm hg hd hx' hy' ht
  simp only [axisMap,Function.comp_apply,(by'.coord p).left_inv hy] at hk
  exact hk.trans (form _ _).symm

include form in
omit [SecondCountableTopology X] in
theorem match_of_axis (hl : AtOrigin L P) (hr : AtOrigin R P)
    {k : J} {x : X} (h : AxisWindow L R T k x) : Match L R k x := by
  let := bx.charted
  let c := PoleChart.chosen bx L.j
  let d := PoleChart.chosen bx R.j
  obtain ⟨W,hW,hp,hx,hu,ht,hv,y,hy,hz,hk,hi',hj',ei,ej,hL,hR⟩ := h
  refine ⟨W,hW,hp,hx,hu,ht,hv,c (i.val.base y),hz,?_⟩
  change L.phase k * L.frame.ε (c (i.val.base y)) =
    R.phase k * R.frame.ε (d (c.symm (c (i.val.base y))))
  rw [c.left_inv hy]
  unfold c d
  rw [at_axis L T P r form hl hL,at_axis R T P r form hr hR,Local.phase,Local.phase,ei,ej,
    P.scaled b k L.D.k y hk hi',P.scaled b k R.D.k y hk hj']

variable (hi gx s b m gy v w)


structure AxisAtlas (Ω : Set X) (T : Turns s m) (P : BasePhase s m) where
  I : Type
  support : Finset J
  χ : J → X → ℝ
  base : J → X → Y
  eqn : J → X → ℂ
  ε : I → J → X → ℂ
  patch : ∀ r, Local hi gx s b m gy v w ⟨support,χ,base,eqn,ε r⟩
  cover : ∀ x ∈ Ω, ∃ r, x ∈ (PoleChart.chosen bx (patch r).j).source ∧
    PoleChart.chosen bx (patch r).j x ∈ (patch r).D.U
  origin : ∀ r, AtOrigin (patch r) P
  window : ∀ r l k x, (patch r).carrier k x → (patch l).carrier k x →
    AxisWindow (patch r) (patch l) T k x

variable {hi gx s b m gy v w T P} {Ω : Set X}

def AxisAtlas.pointed (D : AxisAtlas hi gx s b m gy v w Ω T P)
    (r : J → ℂ) (form : ∀ j x, P.u j x = r j * Complex.exp (-T.log j x)) :
    PointedAtlas hi gx s b m gy v w Ω where
  I := D.I
  support := D.support
  χ := D.χ
  base := D.base
  eqn := D.eqn
  ε := D.ε
  patch := D.patch
  cover := D.cover
  points i l _ _ hi' hl' :=
    match_of_axis _ _ T P r form (D.origin i) (D.origin l) (D.window i l _ _ hi' hl')

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.at_axis
#print axioms KT3.SerreRestriction.StepTwo.match_of_axis
#print axioms KT3.SerreRestriction.StepTwo.AxisAtlas.pointed
