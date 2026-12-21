import CorrectionStages
import CorrectionRoot

/-! # A single inverse per chart, independent of the base point and overlap -/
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

variable (f : Site U → ℕ → ℂ) {C ρ : ℝ}

def solvesAt (j : J) (x : X) (v : ℂ) : Prop :=
  v + (∑' m : ℕ, P.correctionAt f j x (m+1) * v^(m+2)) = P.w j x

def corrected (j : J) (x : X) : ℂ :=
  selectedRoot (P.solvesAt f j x)

theorem corrected_solution (hC : 0 < C) (hρ : 0 < ρ) (he : UniformEstimate f C ρ)
    (hf : P.FiniteSystem f N) (hj : p ∈ U j) (hk : p ∈ U k) :
    Solution (P.z j p) (P.indexAt j hk) f (P.variableAt j k)
      (P.corrected f k ∘ (P.c j).symm) := by
  have hr := P.regular_family f hj hk (fun m => hf.hol (m+1) (Nat.succ_pos m))
  apply (he.selected_solution hC hρ (P.variable_hol hj hk) (P.variable_zero hj hk) hr).congr
  filter_upwards [((P.c j).tendsto_symm (P.inside hj)).eventually
    ((P.W k).isOpen.eventually_mem ((P.trace k p).mpr hk))] with z hz
  rw [Function.comp_apply,corrected]
  apply congrArg selectedRoot
  funext v
  simp only [solvesAt,variableAt,correctionAt,indexAt,P.read_site _ hk hz]

/-- All parts of the equation hold on an ambient neighborhood, and the
solution takes values inside any prescribed positive convergence radius. -/
theorem corrected_near (hC : 0 < C) (hρ : 0 < ρ) (he : UniformEstimate f C ρ)
    (hf : P.FiniteSystem f N) (hj : p ∈ U j) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (show X from i.val.base p), AX.Good (P.corrected f j) x ∧
      ‖P.corrected f j x‖ < r ∧ P.solvesAt f j x (P.corrected f j x) ∧
      (P.corrected f j x = 0 ↔ P.w j x = 0) := by
  have hs := P.corrected_solution f hC hρ he hf hj hj
  have hj' := P.inside hj
  have hg : AX.Good (P.corrected f j) (i.val.base p) :=
    (Atlas.good_iff (P.ambient j) hj').mpr hs.analytic
  have hz : P.corrected f j (i.val.base p) = 0 := by
    simpa only [Function.comp_apply,z,(P.c j).left_inv hj'] using hs.zero
  have ht := (P.c j).continuousAt hj'
  have hb := hg.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖P.corrected f j (i.val.base p)‖ < r by rw [hz,norm_zero]; exact hr))
  filter_upwards [hg.near,hb,ht.eventually hs.equation,ht.eventually hs.divisor,
    (P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj)] with x ha hx heq hd hw
  refine ⟨ha,hx,?_,?_⟩
  · simpa only [Function.comp_apply,solvesAt,variableAt,indexAt,correctionAt,
      (P.c j).left_inv (P.src j hw),P.read_site _ hj hw] using heq
  · simpa only [Function.comp_apply,variableAt,(P.c j).left_inv (P.src j hw)] using hd

theorem corrected_transition (hC : 0 < C) (hρ : 0 < ρ) (he : UniformEstimate f C ρ)
    (hn : P.Normalized N) (hf : P.FiniteSystem f N) (hj : p ∈ U j) (hk : p ∈ U k) :
    ∀ᶠ x in 𝓝 (show X from i.val.base p),
      transition N j k p * P.corrected f k x = P.corrected f j x := by
  have hg := he.exact_transition hC hρ
    (fun m hm => P.stages_of_system f hn hf m hm _ (P.tested hn hj hk))
    (P.corrected_solution f hC hρ he hf hj hj) (P.corrected_solution f hC hρ he hf hj hk)
  filter_upwards [((P.c j).continuousAt (P.inside hj)).eventually hg,
    (P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj)] with x heq hw
  simpa only [testingPair,Function.comp_apply,(P.c j).left_inv (P.src j hw)] using heq

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.corrected_solution
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.corrected_near
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.corrected_transition
