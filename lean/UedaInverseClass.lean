import HypersurfaceUedaClass
import PrincipalCorrection

/-! # §2.4. The sign relating normalized inverse powers to the Ueda class -/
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

namespace KT3.CI.Ueda
noncomputable section
open KT3.SerreRestriction.StepTwo KT3.FlatPicard
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n m : ℕ} {P : ProductCover i U n} {N : Edges U Torus}
    {u : J → X → ℂ} (h : P.JetSystem N m u)
    {j k l : J} {p : Y}

open UedaExpansion

/-- The meromorphic term 1/(μ u_j^μ) of the one-step calculation. -/
def inverseFamily (m : ℕ) (u : J → X → ℂ) (j : J) (x : X) : ℂ :=
  normalized (m+1) (u j x)

theorem inverse_diff (x : X) :
    inverseDiff N m u j k p x =
      transition (negative N (m+1)) j k p * inverseFamily m u k x - inverseFamily m u j x := by
  simp only [inverseDiff,inverseFamily,UedaExpansion.normalized,one_div,mul_pow,mul_inv,negative_transition,inv_pow]
  ring

include h in
theorem inverse_extends : Principal.Extends P (negative N (m+1)) (inverseFamily m u) := by
  intro j k p hj hk
  obtain ⟨g,hg,he,_⟩ := inverse_extension h hj hk
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with x hx
  exact fun hz => (hx hz).trans (inverse_diff x)

theorem inverse_gamma (hj : p ∈ U j) (hk : p ∈ U k) :
    Principal.gamma (inverse_extends h) j k p = -coeff h j k p := by
  obtain ⟨g,hg,he,hv⟩ := inverse_extension h hj hk
  refine Eq.trans (Principal.read_gamma _ hj hk hg ?_) hv
  filter_upwards [he] with x hx
  exact fun hz => (hx hz).trans (inverse_diff x)

theorem same_correction (F : J → Y → ℂ) :
    Principal.Corrects (inverse_extends h) F ↔ Corrects h F := by
  refine and_congr_right fun _ => ?_
  exact forall_congr' fun j => forall_congr' fun k => forall_congr' fun p =>
    forall_congr' fun hj => forall_congr' fun hk => by
      rw [negative_transition,inverse_gamma h hj hk,neg_neg]

private theorem derived_opposite {M : Modules.Mod A.object.space.toRingedSpace}
    (cov : iSup U = ⊤) (t s : CechOne.C M U 1)
    (ht : d (CechOne.ab M) U 1 t = 0) (hs : d (CechOne.ab M) U 1 s = 0)
    (he : t = s - s - s) :
    CechOne.derived M cov t ht = -CechOne.derived M cov s hs := by
  subst t
  have hz : d (CechOne.ab M) U 1 (s - s) = 0 := by rw [sub_self,map_zero]
  unfold CechOne.derived
  rw [cl_sub _ _ hz hs,cl_sub _ _ hs hs,sub_self,zero_sub,map_neg]

section
variable [CompactSpace X] [T2Space X] {q : ℕ}
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    {P : ProductCover i U (q+1)} (cov : iSup U = ⊤)
    (cl : Cech.Closed N) (hn : P.Normalized N) (h : P.JetSystem N m u)

local notation "B" => conormalFrame hi bx by' P (m+1)
local notation "H" => conormal_presents hi bx by' P cov hn (m+1)

/-- In H¹ of the actual conormal power the class of the normalized
inverse-power differences equals the negative of the μth Ueda class. -/
theorem inverse_class :
    Principal.obstruction (inverse_extends h) (negative_closed cl (m+1)) B cov H =
      -uedaClass hi bx by' cov cl hn h := by
  unfold Principal.obstruction uedaClass obstruction Twist.derived
  apply derived_opposite
  apply Twist.one_ext A B
  intro j k y
  rw [Twist.one_sub,Twist.one_sub,Twist.writeOne_eval,Twist.writeOne_eval,
    inverse_gamma h y.property.1 y.property.2,sub_self,zero_sub]

end

end
end KT3.CI.Ueda
#print axioms KT3.CI.Ueda.inverse_diff
#print axioms KT3.CI.Ueda.inverse_extends
#print axioms KT3.CI.Ueda.inverse_gamma
#print axioms KT3.CI.Ueda.same_correction
#print axioms KT3.CI.Ueda.inverse_class
