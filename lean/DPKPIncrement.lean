import DPKPUnsplit

/-! # Auxiliary restrictions for the first two equations of the base scheme -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {S T : Stage} [T2Space S.X] [CompactSpace S.X] [T2Space T.X] [CompactSpace T.X]
    {n k : ℕ}

def twistChi (T : Stage) (n : ℕ) (G : Picard.Classes T.A.object) (t : ℤ) : ℂ :=
  (euler T.A n (Add.add G (t • Line.cl T.L)) : ℂ)

/-- Difference in the direction of a summand D, starting at a twist G. -/
def increment (T : Stage) (n : ℕ) (G D : Picard.Classes T.A.object) (t : ℤ) : ℂ :=
  twistChi T n (G+D) t - twistChi T n G t

theorem increment_cut (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) n)
    (L : HolBundle.Object S.A 1) (hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L)
    (G D : Picard.Classes T.A.object) (t : ℤ) :
    increment T (n+1) G D t - increment T (n+1) G D (t-k) =
      increment ⟨S.X,S.A,L⟩ n (Intersection.restrictLine C.i G) (Intersection.restrictLine C.i D) t := by
  let F : Picard.Classes T.A.object := Line.cl T.L
  have eq (E : Picard.Classes T.A.object) :
      twistChi T (n+1) E t - twistChi T (n+1) E (t-k) =
        twistChi ⟨S.X,S.A,L⟩ n (Intersection.restrictLine C.i E) t := by
    unfold twistChi
    rw [← Int.cast_sub]
    apply congrArg (Int.cast : ℤ → ℂ)
    have e := restrict_chi C (E + t • F)
    change euler T.A (n+1) (E + t • F) -
      euler T.A (n+1) (Sub.sub (E+t • F) (Line.cl (Line.power T.L k))) = _ at e
    rw [Line.power_class,map_add,map_zsmul,show Intersection.restrictLine C.i F = Line.cl L from hL] at e
    change euler T.A (n+1) (E+t • F) - euler T.A (n+1) (E + (t-k) • F) = _
    rw [sub_smul,natCast_zsmul,← add_sub_assoc]
    exact e
  unfold increment
  rw [← map_add,← eq (G+D),← eq G]
  abel

variable [SecondCountableTopology T.X] [ConnectedSpace T.X]

theorem increment_surface (b : T.A.Pure 2) (g : T.L.data.Metric) (hg : g.IsPositive)
    (G D : Picard.Classes T.A.object) (t : ℤ) :
    back 1 (increment T 2 G D) t = (surfaceDegree T D : ℂ) := by
  have e (u : ℤ) : increment T 2 G D u =
      (surfaceEuler T (G+D) u : ℂ) - surfaceEuler T G u := by
    simp only [increment,twistChi,surfaceEuler,Int.cast_sub,sub_sub_sub_cancel_right]
  rw [back,back,back,e,e,← Int.cast_sub,← Int.cast_sub,← Int.cast_sub]
  apply congrArg (Int.cast : ℤ → ℂ)
  have a := unit_step (T := T) b g hg (G+D) t
  have c := unit_step (T := T) b g hg G t
  rw [surface_add b g hg G D] at a
  omega

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.increment_cut
#print axioms KT3.CI.DP.Hilbert.increment_surface
