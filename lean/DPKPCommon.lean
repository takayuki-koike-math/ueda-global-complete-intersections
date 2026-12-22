import DPKPBase
import ANNS.ChapterIII.CartierDecomposition
import ANNS.ChapterIII.CartierProducts

/-! # Common Cartier factors of the two equations on a surface -/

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

variable {R : LocRingSpC} {F G : Along.Family R}

theorem effective_ratio (a : RegularFamily F) (c : RegularFamily G)
    (hd : ∀ x, G.germ x ∣ F.germ x) :
    Effective (ofFamily a / ofFamily c) := by
  apply effective_iff.mpr
  intro x
  obtain ⟨u,hu⟩ := hd x
  have h := a x
  rw [hu] at h
  have h' : u ∈ (LocalRing R x)⁰ := (mul_mem_nonZeroDivisors.mp h).2
  refine ⟨⟨u,h'⟩,?_⟩
  rw [map_div]
  change positive h' = positive (a x) / positive (c x)
  have e : positive h' * positive (c x) = positive (a x) := by
    rw [← positive_mul,same_positive]
    exact Associated.of_eq ((mul_comm _ _).trans hu.symm)
  have cancel {G : Type} [CommGroup G] (v w : G) : v = v * w / w := by
    rw [div_eq_mul_inv,mul_assoc,mul_inv_cancel,mul_one]
  rw [← e]
  exact cancel (G := Fiber R x) (positive h') (positive (c x))

/-- Decompose the ratio into relatively prime local equations. If the
two zero divisors differ, their reduced numerator is a nonempty part
of the first divisor as soon as the reduced denominator is nontrivial. -/
theorem coprime_of_unsplit (h : IsComplexManifold R)
    (a : RegularFamily F) (c : RegularFamily G)
    (hne : ofFamily a ≠ ofFamily c)
    (hs : ∀ D : Cartier.Divisor R, Effective D → Effective (ofFamily a / D) →
      D = 1 ∨ ofFamily a / D = 1)
    (he : ∀ D E : Cartier.Divisor R, Effective D → Effective E →
      pic D = pic E → D = 1 → E = 1)
    (hp : pic (ofFamily a) = pic (ofFamily c)) :
    ∀ x, IsRelPrime (F.germ x) (G.germ x) := by
  obtain ⟨P,hP,hr⟩ := decompose h (ofFamily a / ofFamily c)
  let D := ofFamily P.regNum
  let E := ofFamily P.regDen
  have e : D / E = ofFamily a / ofFamily c := Pair.presents_iff.mp hP
  have hd : ∀ x, P.num.germ x ∣ F.germ x := by
    intro x
    obtain ⟨_,h₁,h₂⟩ := (corollary_2_5 h).2 x
    have he' := hP x
    rw [map_div] at he'
    have u := (fraction_compare (P.regNum x) (P.regDen x) (a x) (c x)).mp he'
    exact (hr x).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans u.dvd)
  have hD := effective_family P.regNum
  have hE := effective_family P.regDen
  rcases hs D hD (effective_ratio a P.regNum hd) with hu|hu
  · have H := congrArg pic e
    rw [div_eq_mul_inv,div_eq_mul_inv,pic_mul,pic_mul,pic_inv,pic_inv,hp,add_neg_cancel] at H
    have hu' := he D E hD hE (sub_eq_zero.mp (by rw [sub_eq_add_neg];exact H)) hu
    exact False.elim (hne (div_eq_one.mp (e.symm.trans (by rw [hu,hu',div_one]))))
  have hF : ofFamily a = D := div_eq_one.mp hu
  rw [hF] at e
  have hG : ofFamily c = E := (div_right_inj.mp e).symm
  intro x
  have hf := (same_positive (a x) (P.regNum x)).mp (congrArg (Cartier.value R x) hF)
  have hg := (same_positive (c x) (P.regDen x)).mp (congrArg (Cartier.value R x) hG)
  exact fun _ d d' => hr x (d.trans hf.dvd) (d'.trans hg.dvd)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.effective_ratio
#print axioms KT3.CI.DP.Hilbert.coprime_of_unsplit
