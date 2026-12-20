import ExteriorDolbeault
import ExteriorEquation
import KahlerPull

/-! # The exterior product with the conjugate of a holomorphic one-form

The test form is the actual Kähler representative. A unitary scalar frame
reduces its holomorphic differential to conjugation of the zero Dolbeault
differential. In the denominator we take the image of a generator of the
ideal sheaf, whose nonvanishing on the exterior follows from the embedding.
-/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat Filter Topology TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry HolBundle Bidegree.WithFrame
open HolBundle.Presentation (IsUnitaryFlat)
open Bidegree.WithFrame.Connection
open CategoryTheory KT3.CanonicalDual KT3.DolbeaultExt KahlerOne StructureDual
open ANNS.ChapterII ANNS.ChapterII.Ringed
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 195000
set_option maxRecDepth 7400

variable {X Y : TopCat.{0}} {A : Atlas X} {AY : Atlas Y} {q n : ℕ}
    {i : AY.object ⟶ A.object} {S : Opens X} {x : X}

/-- The dual of an orthonormal scalar display has the preferred test
coordinates. Such displays can be chosen within any prescribed open set. -/
def UnitaryTest (c : (Forms A).Inside ⊤) : Prop :=
  ∃ a : (Forms A).Inside ⊤, (metric A).M a.val = 1 ∧
    c = (IsUnitaryFlat.scalarPartners A).inside a

theorem unitary_test_at (A : Atlas X) (hx : x ∈ S) :
    ∃ c : (Forms A).Inside ⊤, x ∈ c.val.base ∧ c.val.base ≤ S ∧ UnitaryTest c := by
  obtain ⟨a,ha⟩ := (Forms A).displays_cover x
  obtain ⟨j,hj⟩ := (Forms A).cover x
  let d : (Forms A).Inside ⊤ := ⟨IsUnitaryFlat.adapted (a.cut S) j, le_top⟩
  exact ⟨(IsUnitaryFlat.scalarPartners A).inside d,⟨⟨ha,hx⟩,hj⟩,fun _ h => h.1.2,
    d,(IsUnitaryFlat.trivial A 1).identity_matrix (a.cut S) j,rfl⟩

theorem UnitaryTest.anti {c : (Forms A).Inside ⊤} (hc : UnitaryTest c)
    (b : A.Pure n) (v : HolOne b) :
    onForms c.val.domain .hol ((antiForm b v).val c 0) = 0 := by
  obtain ⟨a,ha,rfl⟩ := hc
  let P := IsUnitaryFlat.scalarPartners A
  have he : (antiForm b v).val (P.inside a) 0 =
      cbar a.val.domain ((cycle b v).val.val a 0) :=
    P.conjugate_at (metric A) (cycle b v).val (a := a) ha 0
  have hz : (Forms A).dbar ⊤ 1 0 (cycle b v).val = 0 := (cycle b v).property
  have h0 : onForms a.val.domain .anti ((cycle b v).val.val a 0) = 0 :=
    congrArg (fun t : (Forms A).Form ⊤ 1 1 => t.val a 0) hz
  change onForms a.val.domain .hol ((antiForm b v).val (P.inside a) 0) = 0
  rw [he]
  exact (cbar_partial .anti ((cycle b v).val.val a 0)).symm.trans
    ((congrArg (cbar a.val.domain) h0).trans (map_zero _))

variable [CompactSpace X] [T2Space X] {b : A.Pure (q+1+1)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Object A 1} {z : E}

namespace DisplayRead.Chart
variable {D : DisplayRead (line A) E x} (C : D.Chart z)

/-- Only the coordinate law of the inclusion, the unmodified Dolbeault
equation, and the local expression of the polar product enter here. -/
def kahlerLift (hi : ClosedEmbedding.Presentation i) (hx : x ∉ Set.range i.val.base)
    (g : Fundamental.Metric b) (hg : g.Kahler) (v : HolOne b)
    (hc : UnitaryTest D.a)
    (I : FormMap (𝟙 X) b b (line A) B)
    (e : (dualPresentation B).Frame S) (h : D.a.val.base ≤ S)
    (r : Descent.Frame (IdealSequence.sheaf i) S)
    (hr : Inclusion D I e h (IdealSequence.eqn r))
    (a : (dualPresentation B).Form ⊤ (q+1+1) q)
    (W : (dualPresentation (line A)).Form ⊤ (q+1+1) (q+1))
    (hw : I.onOpen (q+1) ⊤ W = (dualPresentation B).dbar ⊤ (q+1+1) q a)
    {s : E → Form E (2*(q+1)+1)}
    (hs : s =ᶠ[𝓝 z] fun y =>
      wedge ((D.equation (IdealSequence.eqn r) (C.φ y))⁻¹ • C.numerator e h a y)
        (C.test (antiForm b v) y)) :
    LocalLift D (antiCycle g hg v).val W s z := by
  rw [antiCycle_val]
  have hu : (Forms A).dbar ⊤ 0 1 (antiForm b v) = 0 := by
    rw [← antiCycle_val g hg]
    exact (antiCycle g hg v).property
  exact C.localLift I e h (IdealSequence.eqn r) a W hr
    (IdealSequence.eqn_ne hi r (h D.base) hx) hw (antiForm b v) hu (hc.anti b v) hs

end DisplayRead.Chart
end
end KT3.SerreTube
#print axioms KT3.SerreTube.unitary_test_at
#print axioms KT3.SerreTube.UnitaryTest.anti
#print axioms KT3.SerreTube.DisplayRead.Chart.kahlerLift
