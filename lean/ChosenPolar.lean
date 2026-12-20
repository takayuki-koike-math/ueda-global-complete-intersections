import CentralTestFirst
import TransverseStep
import PositiveFace

/-! # The central integral for the chosen smooth representative in Step 2 -/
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


namespace Transverse

variable (G : Tubes hi gx gy hy) (v : Space gy)
    (ξ : Serre.Group AX (pole i bx) q)

def chosen (v : Space gy) (ξ : Serre.Group AX (pole i bx) q)
    (P : Normal.Patch Y (q+1)) : Prop :=
  ∀ y, Nonempty (TestFiber (bx := bx) hi gy (antiCycle gy hy (holomorphic gy v))
    (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val P y
    (ComplexTangent.H (q+1)) (ComplexTangent.H (q+1+1)))

variable (P : Normal.Patch Y (q+1)) (R : chosen hi gy hy v ξ P)

open MeasureTheory
include R G hx in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem central_identity :
    (let _ := borel Y
     ∫ y, P.theta y ∂Serre.Excision.volume gy) =
      (traceDuality hi gx hx gy hy G).serreY
        ((traceDuality hi gx hx gy hy G).residue ξ) (hodge gy hy v) := by
  let W := CanonicalDual.representative (idealLineIso hi bx by') bx q ξ
  let θ := traceCycle hi W
  let u := antiCycle gy hy (holomorphic gy v)
  have he : P.theta = fun y => -Serre.Excision.density (E := line A) gy u.val θ.val y :=
    funext fun y => test_density (bx := bx) hi gy u W.val P (θ := θ) rfl (Classical.choice (R y))
  have h : antiClass by' u = hodge gy hy v :=
    (dol_eq _ by').trans (conjugate_class gy hy _).symm
  have hθ : CanonicalDual.project (iso A) by' q θ =
      (traceDuality hi gx hx gy hy G).residue ξ :=
    (trace_project hi gx hx gy hy G W).trans
      (congrArg _ (CanonicalDual.represents (idealLineIso hi bx by') bx q ξ))
  let _ := borel Y
  rw [he]
  refine (integral_neg (fun y => Serre.Excision.density (E := line A) gy u.val θ.val y)).trans ?_
  change -Serre.integral (E := line A) gy u.val θ.val = _
  rw [← testFirst_eq,testFirst_pairing,h,hθ]
  rfl

def polar (R : chosen hi gy hy v ξ P) :
    PolarModel ((traceDuality hi gx hx gy hy G).serreY
      ((traceDuality hi gx hx gy hy G).residue ξ) (hodge gy hy v)) := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  exact { X := Y, μ := HodgeVolume.dV gy, dim := q+1, P := P,
          representative := central_identity hi gx hx gy hy G v ξ P R }

end Transverse
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.Transverse.central_identity
#print axioms KT3.LaurentFamily.Transverse.polar
