import DPKPRestriction

/-! # Cohomology in intermediate degrees on the auxiliary flag -/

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

open Filter Set ComplexTangent
open scoped Topology

open Sequence

theorem target_zero {R : Type} [Ring R] (c : ℂ →+* R) {A B : ModuleCat.{0} R}
    {f : A ⟶ B} (h : Scalar.dim c B = 0) (hf : Scalar.finite c B) : Sequence.rank c f = 0 := by
  let _ := Scalar.scalars c A
  let _ := Scalar.scalars c B
  let _ : FiniteDimensional ℂ B := hf
  have e := (LinearMap.range (Scalar.convert c f)).finrank_le
  have hz : Module.finrank ℂ B = 0 := h
  unfold Sequence.rank
  dsimp only
  omega

variable {S T : Stage} [T2Space T.X] [CompactSpace T.X] [T2Space S.X] [CompactSpace S.X]
    {m n q : ℕ}

theorem middle_cut {i : S.A.object ⟶ T.A.object} (hi : ClosedEmbedding.Presentation i)
    (b : T.A.Pure (n+1)) (a : S.A.Pure n)
    {A B : Serre.Coefficients T.A} {D : Serre.Coefficients S.A}
    (hA : Modules.Invertible A) (hB : Modules.Invertible B) (hD : Modules.Invertible D)
    {f : A ⟶ B} {g : B ⟶ ImageComparison.direct i D} {w : f ≫ g = 0}
    (ex : (ShortComplex.mk f g w).ShortExact)
    (hu : h T.A q (lineClass B hB) = 0)
    (hv : h T.A (q+1) (lineClass A hA) = 0) :
    h S.A q (lineClass D hD) = 0 := by
  have he := (proposition_3_47_iii (CurveIndex.sections T.A.object) ex q).2.1
  have hh := at_middle T.A.object.scalar he (push_finite a hD hi q)
  rw [at_end _ hu (group_finite b hB q),target_zero _ hv (group_finite b hA (q+1)),
    add_zero] at hh
  have hz : Module.finrank ℂ (Serre.Group T.A (ImageComparison.direct i D) q) = 0 :=
    Int.ofNat_eq_zero.mp hh
  exact (ImageComparison.equivalence hi D q).finrank_eq.symm.trans hz

open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence CLPT

theorem middle_restrict (C : Cut S T n) (D : Picard.Classes T.A.object)
    (hu : h T.A q D = 0) (hv : h T.A (q+1) (Sub.sub D (Line.cl T.L)) = 0) :
    h S.A q (Intersection.restrictLine C.i D) = 0 := by
  revert hu hv
  let := C.countable
  refine Quotient.inductionOn D ?_
  rintro ⟨M,hM⟩ hu hv
  change h T.A (q+1) (Sub.sub (lineClass M hM) (Line.cl T.L)) = 0 at hv
  change h S.A q (Intersection.restrictLine C.i (lineClass M hM)) = 0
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
  rw [Intersection.restrict_apply]
  rw [show Sub.sub (lineClass M hM) (Line.cl T.L) = _ from he] at hv
  exact middle_cut C.closed C.large C.small hK hM hp
    (Divisor.short C.closed hI hM (Iso.refl _) (Iso.refl _)) hu hv

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.target_zero
#print axioms KT3.CI.DP.Hilbert.middle_cut
#print axioms KT3.CI.DP.Hilbert.middle_restrict
