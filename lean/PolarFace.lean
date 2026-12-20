import PolarFactor
import ExteriorPolarCover

/-! # The pole on each oriented boundary chart

The horizontal coefficient is read from a contraction of the smooth
numerator. Its factorization by the holomorphic differential is proved
by bidegree and transversality.
-/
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
set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (S : ResidueForms hi ι p) (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


namespace PolarRead
variable {hi gx gy S} {C : Charts gx gy Ω P t} {x : Y} {l : ℝ}
    (K : PolarRead hi gx gy S C (C.j x l) (C.y x l))

/-- The form obtained by division by the differential, before multiplication
by the test one-form. -/
def quotient (a : PoleForm hi bx by') (e : C.F.E) : Form C.F.E (2*q+1) :=
  normalQuotient (C.T x l).dw (K.J.numerator K.e K.h a (C.y x l)) e

def OnFace (u : HolOne bx) (a : PoleForm hi bx by') : Prop :=
  K.denominator (C.y x l) = P.w x (t • Normal.dir l) ∧
  (C.T x l).dw = dc K.denominator (C.y x l) ∧
  ∃ e : C.F.E, oneToLinear (C.T x l).dw e ≠ 0 ∧
    (C.T x l).u = wedge (K.quotient a e) (K.D.anti (antiForm bx u))

omit [T2Space Y] in
theorem face (u : HolOne bx) (a : PoleForm hi bx by') (h : K.OnFace u a) :
    ∃ (γ : Form C.F.E (2*q+1)) (β : Form C.F.E 1),
      K.product u a (C.y x l) =
        wedge ((P.w x (t • Normal.dir l))⁻¹ • left (C.T x l).dw γ) β ∧
      (C.T x l).u = wedge γ β := by
  obtain ⟨h₁,h₂,e,he,hu⟩ := h
  refine ⟨K.quotient a e,K.D.anti (antiForm bx u),?_,hu⟩
  have hv : K.J.numerator K.e K.h a (C.y x l) = left (C.T x l).dw (K.quotient a e) :=
    K.J.numerator_factor (b := bx) K.e K.h (eqn K.r) a (C.T x l).dw h₂ e he
  rw [product,h₁,hv,K.J.test_at]

end PolarRead
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PolarRead.face
