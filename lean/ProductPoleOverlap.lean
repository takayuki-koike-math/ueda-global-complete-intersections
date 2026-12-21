import ProductPoleSections

/-! # Compatibility of meromorphic coordinates with the pole sheaf on overlaps -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open KT3.FlatExtension
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n) (cov : iSup U = ⊤)
    (L : HolBundle.Object A 1)

open AnalyticGeometry.Cartier.Pullback Descent Descent.Frame


theorem gen_value (j k : J) (p : ↥(patches P.W j ⊓ patches P.W k)) :
    (FlatPicard.atlas AX P.W).object.value p (coeff (P.gen j) (P.gen k) inf_le_left inf_le_right) =
      P.factor j k p.val.val :=
  LinePull.restricted_coeff (AX := AX) (A := FlatPicard.atlas AX P.W)
    (O := patches P.W) P.inclusion P.frame (fun _ _ => Iff.rfl)
    j k _ inf_le_left inf_le_right p

theorem w_change (j k : J) (x : X) (hx : x ∈ P.W j ⊓ P.W k) :
    P.w k x = P.factor j k x * P.w j x :=
  (op_eq (P.frame j) (P.frame k) hx.1 hx.2).self_of_nhds

variable {P cov L}
namespace UnitLift
variable (D : P.UnitLift cov L)

def poleTau (ν : ℕ) (j k : J) (x : X) : ℂ :=
  if h : x ∈ P.W j ⊓ P.W k then
    (FlatPicard.atlas AX P.W).object.value (U := patches P.W j ⊓ patches P.W k)
      ⟨⟨x,Opens.mem_iSup.mpr ⟨j,h.1⟩⟩,h⟩
      (coeff (D.poleFrame ν j) (D.poleFrame ν k) inf_le_left inf_le_right)
  else 0

theorem poleTau_eq (ν : ℕ) (j k : J) (x : X) (hx : x ∈ P.W j ⊓ P.W k) :
    D.poleTau ν j k x = D.tau j k x * P.factor k j x ^ ν := by
  rw [poleTau,tau,dite_eq_left hx,dite_eq_left hx,D.change,map_mul,map_pow]
  congr 2
  exact LinePull.restricted_coeff (AX := AX) (A := FlatPicard.atlas AX P.W)
    (O := patches P.W) P.inclusion P.frame (fun _ _ => Iff.rfl) k j
    (patches P.W j ⊓ patches P.W k) inf_le_right inf_le_left
    ⟨⟨x,Opens.mem_iSup.mpr ⟨j,hx.1⟩⟩,hx⟩

theorem cross (ν : ℕ) (j k : J) (x : X) (hx : x ∈ P.W j ⊓ P.W k) :
    D.poleTau ν j k x * P.w k x ^ ν = D.tau j k x * P.w j x ^ ν := by
  rw [D.poleTau_eq ν j k x hx,mul_assoc,← mul_pow,← P.w_change k j x ⟨hx.2,hx.1⟩]

def hol (ν : ℕ) (s : D.Sections ν) (j : J) (x : X) : ℂ :=
  Atlas.extend (A := AX) (W := P.W j) (D.numerator ν j (s j)) x

theorem overlap (ν : ℕ) (s : D.Sections ν) (j k : J) (x : X) (hx : x ∈ P.W j ⊓ P.W k)
    (hw : P.w j x ≠ 0) :
    (D.tau j k x * D.meromorphic ν s k x - D.meromorphic ν s j x) * P.w j x ^ ν =
      D.poleTau ν j k x * D.hol ν s k x - D.hol ν s j x := by
  have hk : P.w k x ≠ 0 := right_ne_zero_of_mul (a := P.factor k j x) (by
    rw [← P.w_change k j x ⟨hx.2,hx.1⟩]; exact hw)
  have e (l : J) (hl : P.w l x ≠ 0) :
      D.meromorphic ν s l x * P.w l x ^ ν = D.hol ν s l x :=
    div_mul_cancel₀ _ (pow_ne_zero _ hl)
  rw [sub_mul,e j hw,← e k hk,mul_comm (D.meromorphic ν s k x),← mul_assoc, D.cross ν j k x hx]
  ring

/-- The numerator difference, computed in the frame of the tensor product,
vanishes to order at least ν+1 exactly when the meromorphic difference is O(w). -/
theorem matches_iff (ν : ℕ) (s : D.Sections ν) :
    D.Matches ν s ↔ ∀ j k p, p ∈ U j → p ∈ U k →
      (fun x => D.poleTau ν j k x * D.hol ν s k x - D.hol ν s j x) =O[
        𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] (fun x => P.w j x ^ (ν+1)) := by
  have mem (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
      ∀ᶠ x in 𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p),
      x ∈ P.W j ⊓ P.W k ∧ P.w j x ≠ 0 :=
    (((P.W j ⊓ P.W k).isOpen.eventually_mem
      (show i.val.base p ∈ P.W j ⊓ P.W k from ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩)).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin
  constructor
  · intro h j k p hj hk
    obtain ⟨C,hC⟩ := (h j k p hj hk).bound
    apply IsBigO.of_bound C
    filter_upwards [mem j k p hj hk,hC] with x hx he
    rw [← D.overlap ν s j k x hx.1 hx.2,norm_mul,pow_succ',norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  · intro h j k p hj hk
    obtain ⟨C,hC⟩ := (h j k p hj hk).bound
    apply IsBigO.of_bound C
    filter_upwards [mem j k p hj hk,hC] with x hx he
    rw [← D.overlap ν s j k x hx.1 hx.2,norm_mul,pow_succ',norm_mul,← mul_assoc] at he
    exact le_of_mul_le_mul_right he (norm_pos_iff.mpr (pow_ne_zero ν hx.2))

end UnitLift

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.matches_iff
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.gen_value
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.w_change
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.poleTau_eq
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.cross
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.overlap
