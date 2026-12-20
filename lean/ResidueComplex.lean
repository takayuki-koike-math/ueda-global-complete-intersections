import TopExtension
import TwistComposition
import GlobalSerre

/-! # The actual residue complex and a lift with regular differential -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open SerreRestriction ResidueCohomology
open ResidueStalks (includePole)
open ResidueStalks.Global (residue adapted exact_sequence)

open DolbeaultExt

def residueComplex (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :
    GlobalComplex hi bx by' :=
  Sequence.ofExtends
    (Extension.extends_map (i := 𝟙 AX.object) bx bx (iso AX) (idealIso hi bx by')
      (Atlas.regular_of_morphism (𝟙 AX.object)) (includePole i bx))
    (Extension.extends_map (i := i) bx by' (idealIso hi bx by') (iso A)
      (Atlas.regular_of_morphism i) (residue hi bx by'))
    (ResidueStalks.composite hi (adapted hi bx by').frames)


omit [PreconnectedSpace X] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem actual_lift (y : K by') :
    ∃ (w : dualCycle bx) (s : PoleForm hi bx by') (θ : dualCycle by'),
      (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' s ∧
      (residueComplex hi bx by').res.onOpen q ⊤ s = θ.val ∧ CanonicalDual.project (iso A) by' q θ = y ∧
      CanonicalDual.project (iso AX) bx (q+1) w =
        connecting hi (adapted hi bx by') y :=
  lift_boundary hi (residueComplex hi bx by') y

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.residueComplex
#print axioms KT3.LaurentFamily.actual_lift
