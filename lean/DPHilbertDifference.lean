import DPHilbertEuler
import DPDegreeTop

/-! # §2.2. Top finite difference of the Euler characteristic -/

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

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [ConnectedSpace T.X]
    [SecondCountableTopology T.X] {r : ℕ} (b : T.A.Pure (r+2))

/-- χ(F), χ(𝒪), χ(F⁻¹), … in that order. -/
def value (T : Stage) (n : ℕ) : ℕ → ℤ
  | 0 => euler T.A n (Line.cl T.L)
  | i+1 => euler T.A n (-(i • Line.cl T.L))

def difference (T : Stage) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (-1 : ℤ)^j * n.choose j * value T n j

variable {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (canonical b) = (r+1) • Line.cl T.L)
include hm hp he

theorem difference_eq :
    difference T (r+2) = (Module.finrank ℂ (Global T.L) : ℤ) - (r+2 : ℕ) + 1 := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  let f := fun j => (-1 : ℤ)^j * (r+2).choose j * value T (r+2) j
  have hz (j : ℕ) (hj : j < r) : f (j+1+1) = 0 := by
    simp only [f,value,euler_negative b T.L g hg he hj,mul_zero]
  have ha : f 0 = Module.finrank ℂ (Global T.L) := by
    simp only [f,value,euler_ample b T.L g hg he,Nat.choose_zero_right,pow_zero,Nat.cast_one,one_mul]
  have hb : f 1 = -((r+2 : ℕ) : ℤ) := by
    simp only [f,value,zero_smul,neg_zero,euler_zero b T.L g hg he,Nat.choose_one_right,pow_one,
      neg_mul,one_mul,mul_one]
  have hc : f (r+2) = 1 := by
    change (-1 : ℤ)^(r+2) * (r+2).choose (r+2) *
      euler T.A (r+2) (-((r+1) • Line.cl T.L)) = 1
    rw [euler_canonical b T.L g hg he,Nat.choose_self,Nat.cast_one,mul_one,
      ← mul_pow,neg_mul_neg,one_mul,one_pow]
  change ∑ j ∈ Finset.range (r+2+1), f j = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ',Finset.sum_range_succ',
    Finset.sum_eq_zero (fun j hj => hz j (Finset.mem_range.mp hj)), ha,hb,hc]
  ring

/-- The external comparison is the leading-term identity for χ, i.e. the
n-th finite difference at 1−n. No dimension of a section space is supplied. -/
theorem sections_of_top_difference
    (hχ : (difference T (r+2) : ℂ) = Degree.top (S:=T) b)
    (hd : Degree.top (S:=T) b = 1) : Module.finrank ℂ (Global T.L) = r+2 := by
  have hh : difference T (r+2) = 1 := by exact_mod_cast hχ.trans hd
  rw [difference_eq b hm hp he] at hh
  omega

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.difference_eq
#print axioms KT3.CI.DP.Hilbert.sections_of_top_difference
