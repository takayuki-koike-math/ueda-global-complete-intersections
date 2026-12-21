import JetCompatibility
import CorrectionAmbient

/-! # The convergent solution has the prescribed formal jets -/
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

variable {d m : ℕ} {u v : J → X → ℂ} {f g : Site U → ℕ → ℂ}
open KT3.Jet (Order)


theorem analytic_system {C ρ : ℝ} (hn : P.Normalized N) (hC : 0 < C) (hρ : 0 < ρ)
    (he : UniformEstimate f C ρ) (hf : P.FiniteSystem f N) (m : ℕ) :
    P.JetSystem N m (P.corrected f) := by
  have hs := fun j p (hj : p ∈ U j) => P.corrected_solution f hC hρ he hf hj hj
  have hg (j : J) (p : Y) (hj : p ∈ U j) : AX.Good (P.corrected f j) (i.val.base p) :=
    (Atlas.good_iff (P.ambient j) (P.inside hj)).mpr (hs j p hj).analytic
  refine ⟨hg,?_,?_⟩
  · intro j p hj
    apply P.fixed_linear_term hj (hg j p hj)
    · filter_upwards [(U j).isOpen.eventually_mem hj] with y hy
      simpa only [Function.comp_apply,z,(P.c j).left_inv (P.inside hy)] using (hs j y hy).zero
    · filter_upwards [(U j).isOpen.eventually_mem hj] with y hy
      exact (hs j y hy).first.fderiv
  · intro j k p hj hk
    apply Jet.Order.of_zero
    filter_upwards [P.corrected_transition f hC hρ he hn hf hj hk] with x hx
    exact sub_eq_zero.mpr hx

def Realizes (f : Site U → ℕ → ℂ) : Prop :=
  ∀ m j p, p ∈ U j → IdealOrder i (i.val.base p) (m+2)
    (fun x => P.finiteRoot f m j x - P.corrected f j x)

theorem realizes {C ρ : ℝ} (hn : P.Normalized N) (hC : 0 < C) (hρ : 0 < ρ)
    (he : UniformEstimate f C ρ) (hf : P.FormalCorrection N f) :
    P.Realizes f := by
  intro m j p hj
  have hs := P.analytic_system hn hC hρ he hf.finite m
  exact (P.order_iff_ideal ((P.trace j p).mpr hj)).mp
    (P.root_agrees hf.formal.1 hs (hf.formal.2 _ _ hs) j p hj)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.analytic_system
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.realizes
