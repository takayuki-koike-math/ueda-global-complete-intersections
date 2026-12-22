import DPKPNumbers

/-! # A divisor degree computed on auxiliary high curves of the del Pezzo surface -/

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

variable {S T : Stage} [T2Space S.X] [CompactSpace S.X]
    [SecondCountableTopology S.X] [ConnectedSpace S.X]

private theorem surface_rr (b : S.A.Pure 1) (D : Picard.Classes S.A.object) :
    euler S.A 1 D = algebraicDegree b D + 1 - genus S.A := by
  have h₀ (E : Picard.Classes S.A.object) : h S.A 0 E = hZero S.A.object E := by
    refine Quotient.inductionOn E ?_
    rintro ⟨M,m⟩
    exact (hZero_group (A := S.A) m).symm
  rw [euler,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_mul,
    pow_one,neg_one_mul,← sub_eq_add_neg,dual b 1 0 rfl,h₀,h₀]
  exact riemann_roch b D

def surfaceEuler (T : Stage) (D : Picard.Classes T.A.object) (t : ℤ) : ℤ :=
  euler T.A 2 (Add.add D (t • Line.cl T.L)) - euler T.A 2 (t • Line.cl T.L)

def surfaceDegree (T : Stage) (D : Picard.Classes T.A.object) : ℤ :=
  surfaceEuler T D 1 - surfaceEuler T D 0

variable [T2Space T.X] [CompactSpace T.X] {k : ℕ}

theorem surface_difference (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) 1)
    (D : Picard.Classes T.A.object) (t : ℤ) :
    surfaceEuler T D t - surfaceEuler T D (t-k) =
      algebraicDegree C.small (Intersection.restrictLine C.i D) := by
  let F : Picard.Classes T.A.object := Line.cl T.L
  have a (E : Picard.Classes T.A.object) :
      euler T.A 2 E - euler T.A 2 (E - k • F) =
        algebraicDegree C.small (Intersection.restrictLine C.i E) + 1 - genus S.A := by
    have h := restrict_chi C E
    change euler T.A 2 E - euler T.A 2 (Sub.sub E (Line.cl (Line.power T.L k))) = _ at h
    rw [Line.power_class,surface_rr (S := S) C.small] at h
    exact h
  have e : D + t • F - k • F = D + (t-k) • F := by
    rw [sub_smul,natCast_zsmul,add_sub_assoc]
  have h := a (D + t • F)
  rw [e,map_add,map_add] at h
  have h' := a (t • F)
  rw [← natCast_zsmul F k,← sub_smul] at h'
  change (euler T.A 2 (D + t • F) - euler T.A 2 (t • F)) -
    (euler T.A 2 (D + (t-k) • F) - euler T.A 2 ((t-k) • F)) = _
  omega

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.surface_difference
