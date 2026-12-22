import DPKPPositiveIncrement

/-! # The two integral summands of the degree-one polarization in §2.1 -/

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

omit [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X] in
private theorem add_increments (n : ℕ) (D E : Picard.Classes T.A.object)
    (he : D+E = Line.cl T.L) (j : ℕ) (t : ℤ) :
    back j (increment T n 0 D) t + back j (increment T n D E) t =
      back (j+1) (chiPower T n) (t+1) := by
  induction j generalizing t with
  | zero =>
    let F : Picard.Classes T.A.object := Line.cl T.L
    have e : F + t • F = (t+1) • F := by rw [add_smul,one_smul,add_comm]
    rw [back,back,back,back,back,add_sub_cancel_right,increment,increment,he,zero_add]
    have hc (x y z : ℂ) : (x-y)+(z-x) = z-y := by abel
    rw [hc]
    change (euler T.A n (F + t • F) : ℂ) - euler T.A n (0 + t • F) = _
    rw [e,zero_add]
    rfl
  | succ j ih =>
    have h := ih (t-1)
    rw [sub_add_cancel] at h
    change (back j (increment T n 0 D) t - back j (increment T n 0 D) (t-1)) +
      (back j (increment T n D E) t - back j (increment T n D E) (t-1)) =
        back (j+1) (chiPower T n) (t+1) - back (j+1) (chiPower T n) (t+1-1)
    rw [add_sub_cancel_right]
    linear_combination ih t - h

variable {r : ℕ} (b : T.A.Pure (r+2)) (g : T.L.data.Metric) (hg : g.IsPositive)
    (hd : Degree.top (S := T) b = 1)
include b hg hd

theorem factor_zero (D E : Picard.Classes T.A.object) (he : D + E = Line.cl T.L)
    (hu : 0 < hZero T.A.object D) (hv : 0 < hZero T.A.object E) :
    D = 0 ∨ E = 0 := by
  by_contra! hf
  obtain ⟨a,ha,ea⟩ := positive_increment b g hg 0 D E he hu hv hf.1
  obtain ⟨c,hc,ec⟩ := positive_increment b g hg D E D ((add_comm _ _).trans he) hv hu hf.2
  have h := add_increments (T := T) (r+2) D E he (r+1) 0
  rw [ea,ec,leading (T := T) b g hg,hd] at h
  have e : a+c = 1 := by exact_mod_cast h
  omega

theorem fundamental_unsplit
    (A : Cartier.Divisor T.A.object) (ha : pic A = Line.cl T.L)
    (D : Cartier.Divisor T.A.object) (hD : Effective D) (hE : Effective (A / D)) :
    D = 1 ∨ A / D = 1 := by
  let E := A / D
  have e : pic D + pic E = Line.cl T.L := by
    rw [← pic_mul,show D * E = A from mul_div_cancel D A,ha]
  exact (factor_zero b g hg hd _ _ e (effective_hZero (T := T) D hD)
    (effective_hZero (T := T) E hE)).imp
      (effective_trivial (T := T) D hD) (effective_trivial (T := T) E hE)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.factor_zero
#print axioms KT3.CI.DP.Hilbert.fundamental_unsplit
