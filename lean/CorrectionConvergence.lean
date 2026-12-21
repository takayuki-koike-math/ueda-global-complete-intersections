import CorrectionGerms
import CorrectionBounds
import CorrectionPower

/-! # The coefficient estimates and the sum of the correction series

The disk is fixed before choosing the family of finite inverse functions.
In particular it is independent of the chart, point and truncation order.
-/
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


def Disk (C ρ r : ℝ) : Prop :=
  0 < r ∧ Summable (fun m : ℕ => Majorant.coeff (C/ρ) (1/ρ) m * r^m)

theorem disk_exists {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) : ∃ r, Disk C ρ r :=
  Majorant.coeff_summable (div_pos hC hρ) (div_pos zero_lt_one hρ)

structure Converges (hn : P.Normalized N) (f : Site U → ℕ → ℂ) (C ρ r : ℝ) : Prop where
  estimate : UniformEstimate f C ρ
  coefficients : Majorized f C ρ
  series : CommonDisk f C ρ r
  inverse : P.GluedInverse f hn

theorem convergence [Nonempty Y] (cov : iSup U = ⊤) (hn : P.Normalized N)
    {C ρ r : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hr : Disk C ρ r)
    (h : PowerBound (P.tests hn) C ρ) (f : Site U → ℕ → ℂ) (hf : P.FiniteSystem f N) :
    P.Converges hn f C ρ r := by
  let : Nonempty (Site U) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show y ∈ iSup U by rw [cov]; trivial)
    exact ⟨⟨j,y,hj⟩⟩
  have he := h.apply_stages (P.stages_of_system f hn hf)
  exact ⟨he,he.majorized hC hρ,he.on_disk hC hρ hr.1 hr.2,P.glued f hn hC hρ h hf⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.disk_exists
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.convergence
