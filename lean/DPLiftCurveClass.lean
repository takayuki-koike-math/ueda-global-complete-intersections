import DPLiftCurveSimple
import DPLiftCurvePull
import DPCanonicalStrict
import DPCanonicalFano

/-! # §2.2. Restricting the exceptional and corrected lines to the original curve -/

open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {r : ℕ}
    [T1Space X]
    (c : Center AX (i.val.base q) r)
    (e : ProjectiveAtlas.Frame (H (r+1)) r)
    {w : X → H r} (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source,
      x ∈ Set.range (show Y → X from i.val.base) ↔ w x = 0)

open HolBundle AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal Blow

variable [T2Space Y] [SecondCountableTopology Y]

theorem exceptional_class (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1) :
    Intersection.restrictLine (liftMap c e hw hS) (Line.cl (Radial.divisorLine c)) =
      pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  let G := fun y : Y => liftCurve c e (i.val.base y)
  have hf : A.Regular c.atlas G := liftMap_regular c e hw hS
  have h0 : c.proj (G q) = i.val.base q := proj_lift c e _
  obtain ⟨k,hk⟩ := raw_cover c (G q) (h0.symm ▸ c.mem)
  have hh : G q ∈ Radial.U c (some k) := hk
  have he : G q ∈ (patch c e).source := liftMap_axis c e hw hS
  obtain ⟨hu,_,hr⟩ := Radial.in_frame c e k hh he
  have hz (y : Y) : Radial.taut c (G y) = 0 ↔ y = q := by
    rw [Radial.zero_iff,show c.proj (G y) = i.val.base y from proj_lift c e _]
    exact hi.closed.injective.eq_iff
  refine point_of_pull (Z := TopCat.of c.space) b hf (Radial.divisorLine c) (Radial.taut c)
    (Radial.presentation c).good hz (some k) hh (hu.comp (hf q)) ?_
    (liftParameter_surj c e hw hS hi b)
  exact (hf q).1.eventually hr

theorem restricted_class (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1)
    (F : HolBundle.Object AX 1) :
    Intersection.restrictLine (liftMap c e hw hS) (Line.cl (Blow.corrected c F)) =
      Intersection.restrictLine i (Line.cl F) -
        pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  rw [Blow.corrected_class,map_sub,exceptional_class c e hw hS hi b,
    ← Intersection.restrict_comp,liftMap_comp]

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.exceptional_class
#print axioms KT3.CI.DP.Strict.restricted_class
