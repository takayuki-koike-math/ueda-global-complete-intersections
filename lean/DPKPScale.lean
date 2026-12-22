import DPKPScaleSlots

/-! # Self-intersection and restriction to a smooth divisor of a positive power -/
open CategoryTheory Set Function Filter TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open AnalyticGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536
namespace KT3.CI.DP.Hilbert
noncomputable section
open Bidegree Bidegree.WithFrame
open HolBundle.Presentation
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open Bidegree.WithFrame.Connection CurrentDR CurrentDR.Pairing ChernProduct
open MeasureTheory CurveIndex

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] {n k : ℕ}

theorem top_of_class (b : T.A.Pure n) (L : HolBundle.Object T.A 1)
    (he : Line.cl L = k • Line.cl T.L) :
    Degree.top (S := (⟨T.X,T.A,L⟩ : Stage)) b =
      (k : ℂ)^n * Degree.top (S := T) b := by
  let _ : MeasurableSpace T.X := borel T.X
  let _ : BorelSpace T.X := ⟨rfl⟩
  exact power_product (T := T) (Trace.manifold (Tangent.Hermitian.choose b)) []
    ⟨T.L,T.L.data.metric_exists.some⟩ ⟨L,L.data.metric_exists.some⟩ he n

theorem top_power (b : T.A.Pure n) (k : ℕ) :
    Degree.top (S := (⟨T.X,T.A,Line.power T.L k⟩ : Stage)) b =
      (k : ℂ)^n * Degree.top (S := T) b :=
  top_of_class (T := T) b _ (Line.power_class _ _)

variable {S : Stage} [SecondCountableTopology T.X] [T2Space S.X]
    [CompactSpace S.X] [SecondCountableTopology S.X] [ConnectedSpace S.X]

theorem top_restrict (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) n)
    (hk : 0 < k) (L : HolBundle.Object S.A 1)
    (hL : Intersection.restrictLine C.i (Line.cl T.L) = Line.cl L) :
    Degree.top (S := (⟨S.X,S.A,L⟩ : Stage)) C.small =
      (k : ℂ) * Degree.top (S := T) C.large := by
  have e : Line.cl S.L = k • Line.cl L := by
    refine C.line.symm.trans ?_
    change Intersection.restrictLine C.i (Line.cl (Line.power T.L k)) = _
    rw [Line.power_class,map_nsmul,hL]
  have eq := top_of_class (T := (⟨S.X,S.A,L⟩ : Stage)) C.small S.L e
  apply mul_left_cancel₀ (pow_ne_zero n (show (k : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hk.ne'))
  calc
    _ = Degree.top (S := S) C.small := eq.symm
    _ = _ := (Degree.step C).symm.trans ((top_power (T := T) C.large k).trans (by
      rw [pow_succ,mul_assoc]))

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.top_of_class
#print axioms KT3.CI.DP.Hilbert.top_power
#print axioms KT3.CI.DP.Hilbert.top_restrict
