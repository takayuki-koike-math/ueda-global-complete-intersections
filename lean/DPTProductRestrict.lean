import DPTProductRestrictMap
import DPHilbertDimension

/-! # §2.1. Restricting each graded piece to an auxiliary smooth divisor -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding AnalyticGeometry
open scoped Topology Classical TensorProduct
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

open CurveIndex
variable {T : Stage}

open KT3.CI.DP.Hilbert.Graded
open AnalyticGeometry.Cartier.Pullback KT3.IdealSequence
variable {S : Stage} {m n k : ℕ}

namespace Graded

theorem surjective_restrict (i : S.A.object ⟶ T.A.object)
    (e : S.M k ≅ FlatIdeal.pull i (T.M k))
    (hs : Function.Surjective ((Divisor.restrict i (T.M k)).val.app (op ⊤))) :
    Function.Surjective (restrictMap i e) := by
  intro t
  obtain ⟨v,hv⟩ := hs (e.hom.val.app (op ⊤) (secOf S k t))
  refine ⟨(secOf T k).symm v,?_⟩
  apply (secOf S k).injective
  have he := restrict_eq i e ((secOf T k).symm v)
  rw [AddEquiv.apply_symm_apply] at he
  have hinj : Function.Injective (e.hom.val.app (op ⊤)) :=
    Function.LeftInverse.injective (g := e.inv.val.app (op ⊤)) (fun z =>
      congrArg (fun f => f.val.app (op ⊤) z) e.hom_inv_id)
  exact hinj (he.trans hv)

theorem lift_shift [CompactSpace T.X]
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n)
    (k : ℕ) (hvan : h T.A 1 (Sub.sub (Line.cl (Line.power T.L k))
      (Line.cl (Line.power T.L m))) = 0) :
    Function.Surjective ((Divisor.restrict C.i (T.M k)).val.app (op ⊤)) := by
  let _ : T2Space T.X := C.t2
  let _ : SecondCountableTopology T.X := C.countable
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl (Line.power T.L m) = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small (Line.power T.L m).rank C.simple C.zeros
  have hK := Framing.invertible_tensor (Line.power T.L k).rank hI
  have hcl : Sub.sub (Line.cl (Line.power T.L k)) (Line.cl (Line.power T.L m)) =
      lineClass (CLPT.K (T.M k) (sheaf C.i)) hK := by
    rw [hL]
    refine (sub_neg_eq_add (Line.cl (Line.power T.L k)) _).trans ?_
    exact (Framing.remark_3_104_tensor (Line.power T.L k).rank hI).symm
  rw [hcl,h_line] at hvan
  let _ := (Serre.lemma_2_121_i (A := T.A) hK.finite 1).1
  have hz := Module.finrank_zero_iff.mp hvan
  have ex := Divisor.short C.closed hI (Line.power T.L k).rank (Iso.refl _) (Iso.refl _)
  have hs := Splitting.epi_of_H1_zero ex (ModuleCat.isZero_iff_subsingleton.mpr hz)
  exact hs

end Graded

theorem restrict_shift [CompactSpace T.X]
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n)
    (L : HolBundle.Object S.A 1)
    (hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L)
    (k : ℕ) (hvan : h T.A 1 (Sub.sub (Line.cl (Line.power T.L k))
      (Line.cl (Line.power T.L m))) = 0) :
    ∃ f : Rk T k →ₗ[ℂ] Rk (⟨S.X,S.A,L⟩ : Stage) k, Function.Surjective f ∧
      ∀ u y, encode (⟨S.X,S.A,L⟩ : Stage) k (f u) y = 0 ↔
        encode T k u (C.i.val.base y) = 0 := by
  let V : Stage := ⟨S.X,S.A,L⟩
  have h : Nonempty (V.M k ≅ FlatIdeal.pull C.i (T.M k)) := by
    apply (class_eq_iff (Line.power L k).rank
      (FramePullback.invertible (ringed C.i) (Line.power T.L k).rank)).mp
    refine Eq.trans ?_ (Intersection.restrict_apply C.i (Line.power T.L k).rank)
    change Line.cl (Line.power L k) = Intersection.restrictLine C.i (Line.cl (Line.power T.L k))
    rw [Line.power_class,Line.power_class,map_nsmul,hL]
  obtain ⟨e⟩ := h
  exact ⟨restrictMap (S := V) (T := T) C.i e,
    surjective_restrict (S := V) (T := T) C.i e (lift_shift (T := T) C k hvan),
    restrict_zeros (S := V) (T := T) C.i e⟩

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Graded.surjective_restrict
#print axioms KT3.CI.DP.Hilbert.Graded.lift_shift
#print axioms KT3.CI.DP.Hilbert.restrict_shift
