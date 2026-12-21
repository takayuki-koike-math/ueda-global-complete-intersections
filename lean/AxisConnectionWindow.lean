import AxisFrames
import TwistedEstimate
import DeformedSequence

/-! # Purely geometric overlap data for the zero section -/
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
variable [T2Space Y]
    {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (m : ℕ) (gy : Fundamental.Metric by') (v : Space gy) (w : HolOne bx)

namespace StepTwo

variable {hi gx s b m gy v w} {G G' : Data J X Y}
    (L : Local hi gx s b m gy v w G) (R : Local hi gx s b m gy v w G')

variable (T : Turns s m)


def AxisSlice (k : J) (y : Y) : Prop :=
  ∃ (p : Y) (V : Set (H (q+1))), IsOpen V ∧ _root_.IsPreconnected V ∧
    L.D.origin ∈ (by'.coord p).source ∧ y ∈ (by'.coord p).source ∧
    by'.coord p L.D.origin ∈ V ∧ by'.coord p y ∈ V ∧
    ∀ z ∈ V, z ∈ (by'.coord p).target ∧ (by'.coord p).symm z ∈ O k ∧
      (by'.coord p).symm z ∈ O L.D.k ∧
      i.val.base ((by'.coord p).symm z) ∈ (PoleChart.chosen bx L.j).source ∧
      axisMap L p z ∈ L.D.U

def GeometricWindow (k : J) (x : X) : Prop :=
  let c := PoleChart.chosen bx L.j
  let d := PoleChart.chosen bx R.j
  let g := c.symm.trans d
  ∃ W, IsOpen W ∧ _root_.IsPreconnected W ∧ c x ∈ W ∧ W ⊆ L.D.U ∧ W ⊆ g.source ∧
    MapsTo g W R.D.U ∧ ∃ y : Y, i.val.base y ∈ c.source ∧ c (i.val.base y) ∈ W ∧
      AxisSlice L k y ∧ AxisSlice R k y

variable {L R} {k : J} {y : Y}

theorem AxisSlice.mem (h : AxisSlice L k y) : y ∈ O k ∧ y ∈ O L.D.k := by
  obtain ⟨p,V,_,_,_,hy,_,hy',hV⟩ := h
  have e := hV _ hy'
  rw [(by'.coord p).left_inv hy] at e
  exact ⟨e.2.1,e.2.2.1⟩

theorem AxisSlice.same (h : AxisSlice L k y) :
    transition (F.edge (s m).q) k L.D.k L.D.origin =
      transition (F.edge (s m).q) k L.D.k y := by
  obtain ⟨p,V,_,hc,hx,hy,hx',hy',hV⟩ := h
  let a := by'.coord p
  let e := F.edge (s m).q
  let b := ![k,L.D.k]
  have hv (z : V) : a.symm z.val ∈ meet O b := by
    have hz := hV _ z.property
    intro r
    fin_cases r
    · exact hz.2.1
    exact hz.2.2.1
  let f : V → meet O b := fun z => ⟨_,hv z⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp
      (a.symm.continuousOn.mono fun z hz => (hV z hz).1)).subtype_mk _
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hc
  have he : IsLocallyConstant (e b).val := (e b).property
  have eq := (he.comp_continuous hf).apply_eq_of_preconnectedSpace ⟨_,hx'⟩ ⟨_,hy'⟩
  have h' (z : V) : Transition.value e k L.D.k (a.symm z.val) = (e b).val (f z) := by
    rw [Transition.value,dite_eq_left (hv z)]
  simp only [Function.comp_apply] at eq
  rw [← h' ⟨_,hx'⟩,← h' ⟨_,hy'⟩] at eq
  simp only [a,(by'.coord p).left_inv hx,(by'.coord p).left_inv hy] at eq
  exact congrArg UedaEstimate.point eq

variable [MeasurableSpace Y] [BorelSpace Y]
omit [CompactSpace X] [T2Space X] [ConnectedSpace Y] in
theorem axis_split
    {η : ℕ → Space gy} (L : OrthogonalLimit (KahlerOne.image gy (KahlerOne.sections i bx by')) η)
    (n : ℕ) :
    η (L.φ n) = restrictForms gy (KahlerOne.sections i bx by')
      (formLift gy (KahlerOne.sections i bx by') (L.parameter n)) + L.b (L.φ n) := by
  rw [formLift_eq]
  exact L.split _

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.AxisSlice.mem
#print axioms KT3.SerreRestriction.StepTwo.AxisSlice.same
#print axioms KT3.SerreRestriction.StepTwo.axis_split
