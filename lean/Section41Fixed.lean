import CorrectionConvergence
import UniformSupremum

/-! # Application of Proposition 4.1 to a fixed system of charts -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} (by' : A.Pure (q+1)) {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)

open SerreRestriction NormalCover Laurent Leading
open Transverse
open AnalyticGeometry.Potentials.FlatLines HolBundle ANNS.ChapterIII.ComplexTangent
open StepTwo
set_option synthInstance.maxSize 65536


open StepTwo.ProductCover

include hx in
theorem section_4_1_fixed [Fintype J] (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)
    (noExt : Nonextension hi bx by') {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    ∃ C ρ r : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ Disk C ρ r ∧
      PowerBound (P.tests hn) C ρ ∧
      ∀ f : Site U → ℕ → ℂ, P.FiniteSystem f N → P.Converges hn f C ρ r := by
  have exclusion := (normal_nonextension_iff by' hi P cov N cl hn).mp noExt
  obtain ⟨C,ρ,hC,hρ,hcap,h⟩ :=
    uniform_supremum by' hi gx hx P hc hne full E cov N cl hn exclusion h₀
  have b := P.power_bound hn cl (fun m hm => P.negative_nonzero by' hi cov N cl hn noExt hm)
    ((ProductCover.bound_iff_norm hC).mpr h)
  obtain ⟨r,hr⟩ := disk_exists hC hρ
  exact ⟨C,ρ,r,hC,hρ,hcap,hr,b,P.convergence cov hn hC hρ hr b⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.section_4_1_fixed
