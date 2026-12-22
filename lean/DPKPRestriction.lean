import DPKPEulerCut

/-! # Restriction of Euler characteristics to auxiliary sections -/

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


open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence CLPT
variable {S T : Stage} [T2Space S.X] [T2Space T.X]
    [CompactSpace S.X] [CompactSpace T.X] {n : ℕ}

theorem restrict_chi (C : Cut S T n) (D : Picard.Classes T.A.object) :
    euler T.A (n+1) D - euler T.A (n+1) (Sub.sub D (Line.cl T.L)) =
      euler S.A n (Intersection.restrictLine C.i D) := by
  let := C.countable
  refine Quotient.inductionOn D ?_
  rintro ⟨M,hM⟩
  change euler T.A _ (lineClass M hM) - euler T.A _ (Sub.sub (lineClass M hM) (Line.cl T.L)) =
    euler S.A _ (Intersection.restrictLine C.i (lineClass M hM))
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl T.L = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  have hK := Framing.invertible_tensor hM hI
  have he : Sub.sub (lineClass M hM) (Line.cl T.L) =
      lineClass (K M (sheaf C.i)) hK := by
    rw [hL]
    refine (sub_neg_eq_add (lineClass M hM) _).trans ?_
    exact (Framing.remark_3_104_tensor hM hI).symm
  have hp := FramePullback.invertible (ringed C.i) hM
  rw [he,Intersection.restrict_apply]
  exact restriction_total C.closed C.large C.small hK hM hp
    (Divisor.short C.closed hI hM (Iso.refl _) (Iso.refl _))

def chiPower (T : Stage) (n : ℕ) (t : ℤ) : ℂ :=
  (euler T.A n (t • Line.cl T.L) : ℂ)

theorem power_difference {k : ℕ} (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) n)
    (L : HolBundle.Object S.A 1) (hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L)
    (t : ℤ) :
    chiPower T (n+1) t - chiPower T (n+1) (t-k) =
      chiPower ⟨S.X,S.A,L⟩ n t := by
  have e := restrict_chi C (t • Line.cl T.L)
  change euler T.A _ _ - euler T.A _ (Sub.sub (t • Line.cl T.L) (Line.cl (Line.power T.L k))) = euler S.A _ _ at e
  rw [Line.power_class,map_zsmul,hL] at e
  unfold chiPower
  rw [← Int.cast_sub,sub_smul,natCast_zsmul]
  exact congrArg (Int.cast : ℤ → ℂ) e

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.restrict_chi
#print axioms KT3.CI.DP.Hilbert.power_difference
