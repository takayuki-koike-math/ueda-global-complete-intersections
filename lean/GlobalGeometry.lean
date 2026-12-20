import GlobalStepOne
import ExteriorPolarCharts

/-! # Reduction of the Serre comparison to charts on the complement and the tube -/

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

variable (S : GlobalComplex hi bx by')



/-- The chart input asks for the polar representative of the given smooth
pole form. Only its trace on Y appears in the central density. -/
def TubeCharts : Prop :=
  ∀ (s : PoleForm hi bx by') (θ : dualCycle by'), S.res.onOpen q ⊤ s = θ.val →
    (∃ w : dualCycle bx, S.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' s) →
    ∀ a, KahlerPolarCharts hi gx gy S a
      (antiCycle gy hy ((KahlerOne.sections i bx by') a)) s θ

variable (G : TubeCharts hi gx gy hy S)

include G hx in
omit [PreconnectedSpace X] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem TubeCharts.read : ReadsPole hi gx hx gy hy S := by
  intro w s θ hw hθ a
  exact (G s θ hθ ⟨w,hw⟩ a).toPolarCharts hx hw

include G hx in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem connecting_transpose (y : K by') :
    connecting hi (adapted hi bx by') y = SerreTube.factor • transpose gx gy (holLinear i) y :=
  residue_transpose hi gx hx gy hy S (G.read hi gx hx gy hy S) y

include G hx in
theorem step_one_trace
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy (KahlerOne.sections i bx by'))ᗮ)
    (hu : ‖v‖ = 1) :
    ∃ Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q,
      ∃ θ : dualCycle by', S.res.onOpen q ⊤ Ξ.val = θ.val ∧
        testFirst gy (antiCycle gy hy (holomorphic gy v)) θ = 1 :=
  step_one_form hi gx hx gy hy S (G.read hi gx hx gy hy S) hv hu

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.TubeCharts.read
#print axioms KT3.LaurentFamily.connecting_transpose
#print axioms KT3.LaurentFamily.step_one_trace
