import DPKPSurfaceDegree
import DPKPEffective
import DPKPCartierClass

/-! # On the surface an effective fundamental divisor cannot split -/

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

open Cartier Cartier.Twist Principal Fractions Along
open scoped nonZeroDivisors
attribute [local instance] CurveIndex.carrierCompact

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]
    [ConnectedSpace T.X]

variable (b : T.A.Pure 2) (g : T.L.data.Metric) (hg : g.IsPositive)
include b hg

/-- A high smooth curve through a zero of an effective summand of F
detects its strictly positive intersection with F. -/
theorem positive_factor (D E : Picard.Classes T.A.object)
    (he : D + E = Line.cl T.L) (hd : 0 < hZero T.A.object D)
    (hf : 0 < hZero T.A.object E) (hD : D ≠ 0) : 0 < surfaceDegree T D := by
  obtain ⟨p,hp⟩ := choose_point (T := T) g hg D E he hd hf hD
  obtain ⟨k,hk⟩ := through_cut (T := T) (n := 0) b g hg p
  obtain ⟨S,C,h₂,hc,hs,hn,hq⟩ := hk (k+2) (by omega)
  have h := hp C (by omega) hq
  rw [surface_scale b g hg D C] at h
  exact pos_of_mul_pos_right h (Int.natCast_nonneg _)

theorem unsplit (hd : Degree.top (S := T) b = 1)
    (A : Cartier.Divisor T.A.object) (ha : pic A = Line.cl T.L)
    (D : Cartier.Divisor T.A.object) (hD : Effective D) (hE : Effective (A / D)) :
    D = 1 ∨ A / D = 1 := by
  let E := A / D
  have e : pic D + pic E = Line.cl T.L := by
    rw [← pic_mul,show D * E = A from mul_div_cancel D A,ha]
  have u := effective_hZero (T := T) D hD
  have v := effective_hZero (T := T) E hE
  by_contra! hf
  have h₁ := positive_factor (T := T) b g hg _ _ e u v
    (mt (effective_trivial (T := T) D hD) hf.1)
  have h₂ := positive_factor (T := T) b g hg _ _ ((add_comm _ _).trans e) v u
    (mt (effective_trivial (T := T) E hE) hf.2)
  have e' := surface_add (T := T) b g hg (pic D) (pic E)
  rw [e,surface_total b g hg hd] at e'
  omega

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.positive_factor
#print axioms KT3.CI.DP.Hilbert.unsplit
