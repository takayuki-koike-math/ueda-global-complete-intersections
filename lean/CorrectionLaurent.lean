import CorrectionBase

/-! # Identifying the finite Laurent polynomials of the correction step -/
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
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable (a : Site U → ℕ → ℂ) (c : Site U → ℂ) {m : ℕ}
/-- Put the corrected constant in degree zero and the given poles in
positive degrees, using the chart label as part of the coefficient index. -/
def finiteData (l : ℕ) : J → Y → ℂ :=
  readBase (if l = 0 then c else fun s => a s l)

theorem finite_zero (hj : p ∈ U j) : finiteData a c 0 j p = c ⟨j,p,hj⟩ := by
  rw [finiteData,ite_eq_left rfl,readBase,dite_eq_left hj]

theorem finite_pos (hj : p ∈ U j) (l : ℕ) (hl : 0 < l) :
    finiteData a c l j p = a ⟨j,p,hj⟩ l := by
  rw [finiteData,ite_eq_right hl.ne',readBase,dite_eq_left hj]

theorem finite_part (m : ℕ) (hj : p ∈ U j) (w : ℂ) :
    PrincipalPart.part m (fun l => finiteData a c (l + 1) j p) w =
      poleSum a m ⟨j,p,hj⟩ w := by
  unfold PrincipalPart.part poleSum
  refine Finset.sum_bij' (fun l _ => l+1) (fun l _ => l-1) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_range,Finset.mem_Icc] at *
    omega
  · intro l hl
    simp only [Finset.mem_range,Finset.mem_Icc] at *
    omega
  · intro l _
    omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    omega
  · intro l _
    exact congrArg (· * w⁻¹ ^ (l+1)) (finite_pos a c hj (l+1) (Nat.succ_pos l))

theorem finite_value (m : ℕ) (hj : p ∈ U j) {x : X} (hx : x ∈ P.W j) :
    Leading.value m (finiteData a c) j (P.projectBase j x) (P.w j x) =
      poleSum a m (P.site hj x) (P.w j x) + c (P.site hj x) := by
  rw [value_eq_part_add,finite_part a c m (P.project hx).1,finite_zero a c (P.project hx).1,
    P.site_eq hj hx]

theorem finite_circle {ρ M : ℝ} (h : ∀ s w, ‖w‖ = ρ → ‖poleSum a m s w‖ ≤ M) :
    CircleBound U m (finiteData a c) ρ M := by
  intro j p hj w hw
  rw [finite_part a c m hj]
  exact h _ _ hw

theorem finite_hol (hn : P.Normalized N)
    (h : ∀ D ∈ P.tests hn, D.Compatible a c m) :
    ∀ l ≤ m, Hol A U (finiteData a c l) := by
  intro l hl j p hp
  have H := (h _ (P.tested hn hp hp)).1
  by_cases h₀ : l = 0
  · rw [h₀,finiteData,ite_eq_left rfl]
    exact P.from_diagonal c hp H.2
  · rw [finiteData,ite_eq_right h₀]
    exact P.from_diagonal (fun s => a s l) hp (H.1 l (Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero h₀,hl⟩))


end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_part
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_value
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_circle
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_hol
