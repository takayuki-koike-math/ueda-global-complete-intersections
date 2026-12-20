import ExteriorGlue
import ExteriorPolarCharts

/-! # Simultaneous real and holomorphic readings of a polar form

The inclusion coefficient and the ideal frame are chosen before taking
the quotient. The underlying real coordinates agree with the given
holomorphic display throughout the branch.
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
set_option maxHeartbeats 1050000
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


structure PolarRead (C : Charts gx gy Ω P t) (j : C.F.C.Index) (z : C.F.E) where
  D : DisplayRead (line AX) C.F.E ((C.F.C.chart j).symm z)
  J : D.Chart z
  U : Opens X
  e : (dualPresentation (idealBundle hi bx by')).Frame U
  h : D.a.val.base ≤ U
  r : Descent.Frame (sheaf i) U
  unitary : UnitaryTest D.a
  incl : DisplayRead.Chart.Inclusion D S.incl e h (eqn r)
  chart : J.T ⊆ (C.F.C.chart j).target
  base : ∀ y ∈ J.T, (C.F.C.chart j).symm y ∈ D.a.val.base
  change : ∀ y ∈ J.T, J.φ y = D.a.val.e ((C.F.C.chart j).symm y)

namespace PolarRead
variable {hi gx gy S} {C : Charts gx gy Ω P t} {j : C.F.C.Index} {z : C.F.E}
    (K : PolarRead hi gx gy S C j z)

def denominator (y : C.F.E) : ℂ := K.D.equation (eqn K.r) (K.J.φ y)

def product (u : HolOne bx) (a : PoleForm hi bx by') (y : C.F.E) :
    Form C.F.E (2*(q+1)+1) :=
  wedge ((K.denominator y)⁻¹ • K.J.numerator K.e K.h a y) (K.J.test (antiForm bx u) y)

include K in
omit [T2Space Y] in
theorem target : z ∈ (C.F.C.chart j).target := K.chart K.J.center

omit [T2Space Y] in
theorem denominator_eq {y : C.F.E} (hy : y ∈ K.J.T) :
    K.denominator y = Atlas.extend (eqn K.r) ((C.F.C.chart j).symm y) := by
  rw [denominator,DisplayRead.equation,Function.comp_apply,K.change y hy,
    K.D.a.val.e.left_inv (K.D.a.val.source (K.base y hy))]

end PolarRead
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PolarRead.denominator_eq
