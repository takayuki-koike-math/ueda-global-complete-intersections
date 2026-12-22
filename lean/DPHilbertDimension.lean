import DPFlagKodaira
import DPPositive
import ANNS.ChapterIII.CurveGenusIndex
import ANNS.ChapterIII.KodairaEmbeddingTheorem

/-! # §2.1. Cohomology dimensions on Picard classes and duality in pure dimension -/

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

variable {X : TopCat.{0}} {A : Atlas X} {n : ℕ} (b : A.Pure n)

/-- The dimension of sheaf cohomology, independent of a line representative. -/
def h (A : Atlas X) (q : ℕ) : Picard.Classes A.object → ℕ :=
  Quotient.lift (s:=lineRelation A.object.space.toRingedSpace)
    (fun L => Module.finrank ℂ (Serre.Group A L.val q))
    (fun _ _ ⟨e⟩ => (Serre.Group.change (A:=A) q e).finrank_eq)

theorem h_line {M : Serre.Coefficients A} (m : Modules.Invertible M) (q : ℕ) :
    h A q (lineClass M m) = Module.finrank ℂ (Serre.Group A M q) := rfl

theorem h_global (L : HolBundle.Object A 1) :
    h A 0 (Line.cl L) = Module.finrank ℂ (Global L) :=
  (hzero L).finrank_eq

variable [T2Space X] [CompactSpace X]

theorem dual (q l : ℕ) (hq : q+l=n) (D : Picard.Classes A.object) :
    h A q D = h A l ((show Picard.Classes A.object from Line.cl (canonical b)) - D) := by
  refine Quotient.inductionOn D ?_
  rintro ⟨M,m⟩
  let d : Modules.Invertible (Tangent.omega b n) :=
    RankDescent.rank_of_iso (canonicalIso b).symm (canonical b).rank
  let f : Modules.Invertible (Serre.twist b M) :=
    Framing.invertible_tensor d (RankDescent.dual_rank m)
  have e₀ : lineClass (Tangent.omega b n) d = Line.cl (canonical b) :=
    (class_eq_iff _ (canonical b).rank).mpr ⟨(canonicalIso b).symm⟩
  have e₁ : lineClass (Serre.twist b M) f = (show Picard.Classes A.object from Line.cl (canonical b)) - lineClass M m :=
    (Framing.remark_3_104_tensor d (RankDescent.dual_rank m)).trans
      (by rw [e₀,RankDescent.dual_class,sub_eq_add_neg])
  change h A q (lineClass M m) = h A l ((show Picard.Classes A.object from Line.cl (canonical b)) - lineClass M m)
  rw [← e₁,h_line,h_line]
  let e := HolBundle.Gluing.sectionIso (A:=A) m
  obtain ⟨_,g⟩ := Serre.finite_pair b e q l
  let u := (Serre.induced e (Tangent.Hermitian.choose b) hq).toLinearEquiv
  let v : StrongDual ℂ (Serre.Group A (Serre.twist b M) l) ≃ₗ[ℂ]
      (Serre.Group A (Serre.twist b M) l →ₗ[ℂ] ℂ) := LinearMap.toContinuousLinearMap.symm
  exact (u.trans v).finrank_eq.trans (by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one])

theorem trivial [ConnectedSpace X] [SecondCountableTopology X]
    (g : Fundamental.Metric b) (hg : g.Kahler) : h A 0 0 = 1 := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  rw [← Line.zero A]
  exact (Serre.ordinary b (E:=Line.trivial A) (Iso.refl _) 0).finrank_eq.symm.trans
    (DeRham.number_origin g hg)

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.h_line
#print axioms KT3.CI.DP.Hilbert.h_global
#print axioms KT3.CI.DP.Hilbert.dual
#print axioms KT3.CI.DP.Hilbert.trivial
