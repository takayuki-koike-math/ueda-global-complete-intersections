import FrameChange
import RotatedAtlas

/-! # Gluing the normalized frame coefficients from pointed overlaps -/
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

def Local.phase (k : J) :=
  b k m * (transition (F.edge (s m).q) k L.D.k L.D.origin)⁻¹

def Local.carrier (k : J) (x : X) : Prop :=
  k ∈ L.D.active ∧ x ∈ (PoleChart.chosen bx L.j).source ∧
    PoleChart.chosen bx L.j x ∈ L.D.V

/-- A connected window for the pair through the given point, and just
one comparison of the phases on that window. -/
def Match (k : J) (x : X) : Prop :=
  letI := bx.charted
  let c := PoleChart.chosen bx L.j
  let d := PoleChart.chosen bx R.j
  let g := c.symm.trans d
  ∃ W, IsOpen W ∧ _root_.IsPreconnected W ∧ c x ∈ W ∧ W ⊆ L.D.U ∧ W ⊆ g.source ∧
    MapsTo g W R.D.U ∧ ∃ z ∈ W, L.phase k * L.frame.ε z = R.phase k * R.frame.ε (g z)

omit [SecondCountableTopology X] in
theorem phase_eq {k : J} {x : X} (hl : L.carrier k x) (hr : R.carrier k x)
    (h : Match L R k x) : G.ε k x = G'.ε k x := by
  let := bx.charted
  let c := PoleChart.chosen bx L.j
  let d := PoleChart.chosen bx R.j
  obtain ⟨W,ho,hp,hm,hu,ht,hv,z,hz,he⟩ := h
  have e := frame_change (α := Projected.connection hi gx gy v) (γ := mixed bx w)
    L.frame R.frame (PoleChart.chart_mem bx L.j) (PoleChart.chart_mem bx R.j)
    L.D.ho R.D.ho ho hp hu ht hv hz hm he
  have el := L.change (c x) hl.2.2 k hl.1
  have er := R.change (d x) hr.2.2 k hr.1
  change L.phase k * L.frame.ε (c x) = R.phase k * R.frame.ε (d (c.symm (c x))) at e
  rw [c.left_inv hl.2.1] at e
  rw [(PoleChart.chosen bx L.j).left_inv hl.2.1] at el
  rw [(PoleChart.chosen bx R.j).left_inv hr.2.1] at er
  exact el.trans (e.trans er.symm)

variable (hi gx s b m gy v w)

structure PointedAtlas (Ω : Set X) where
  I : Type
  support : Finset J
  χ : J → X → ℝ
  base : J → X → Y
  eqn : J → X → ℂ
  ε : I → J → X → ℂ
  patch : ∀ r, Local hi gx s b m gy v w ⟨support,χ,base,eqn,ε r⟩
  cover : ∀ x ∈ Ω, ∃ r, x ∈ (PoleChart.chosen bx (patch r).j).source ∧
    PoleChart.chosen bx (patch r).j x ∈ (patch r).D.U
  points : ∀ r l k x, (patch r).carrier k x → (patch l).carrier k x →
    Match (patch r) (patch l) k x

namespace PointedAtlas
variable {hi gx s b m gy v w} {Ω : Set X} (D : PointedAtlas hi gx s b m gy v w Ω)

def coefficient (k : J) (x : X) : ℂ :=
  if h : ∃ r, (D.patch r).carrier k x then D.ε h.choose k x else 0

omit [SecondCountableTopology X] in
theorem coefficient_eq (r : D.I) {k : J} {x : X} (h : (D.patch r).carrier k x) :
    D.coefficient k x = D.ε r k x := by
  have hex : ∃ l, (D.patch l).carrier k x := ⟨r,h⟩
  rw [coefficient,dite_eq_left hex]
  exact phase_eq _ _ hex.choose_spec h (D.points _ _ _ _ hex.choose_spec h)

def globalData : Data J X Y := ⟨D.support,D.χ,D.base,D.eqn,D.coefficient⟩

def descend (r : D.I) : Local hi gx s b m gy v w D.globalData := by
  let := bx.charted
  let L := D.patch r
  refine ⟨L.j,L.R,L.D,L.sub,L.regular,L.eqn,L.coords,L.frame,L.active,L.off,
    L.weight,L.base,L.normal,?_⟩
  intro z hz k hk
  let c := PoleChart.chosen bx L.j
  have ht : z ∈ c.target := (L.sub (L.D.sub hz)).1
  have hc : L.carrier k (c.symm z) :=
    ⟨hk,c.map_target ht,show c (c.symm z) ∈ L.D.V by rwa [c.right_inv ht]⟩
  exact (D.coefficient_eq r hc).trans (L.change z hz k hk)

def assemble : AtlasData hi gx s b m gy v w Ω :=
  ⟨D.globalData,D.I,D.descend,D.cover⟩

end PointedAtlas
end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.phase_eq
#print axioms KT3.SerreRestriction.StepTwo.PointedAtlas.coefficient_eq
#print axioms KT3.SerreRestriction.StepTwo.PointedAtlas.assemble
