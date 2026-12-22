import MainLinearization
import LinearFrameRestriction
import SemiBergman
import ANNS.ChapterIII.OhsawaSemipositiveMetric
import ANNS.ChapterIII.SmoothMetricExists

/-! # Bergman weights and their transformation under changes of frame -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Semi
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace} {r n : ℕ}
    {U V : Opens X} {x : X}

open CLPT.BundleFrame
variable (s : Fin r → Frame.sec M ⊤) (u : Frame M U) (v : Frame M V)

/-- Sum of the squared norms of the coefficients in the frame u. -/
def mass (z : X) := ∑ j, ‖components s u z j‖ ^ 2

theorem mass_change (hu : x ∈ U) (hv : x ∈ V) :
    mass s u x = ‖ratio u v x‖ ^ 2 * mass s v x := by
  unfold mass
  rw [components_change s u v hu hv, Finset.mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]

theorem mass_zero : mass s u x = 0 ↔ components s u x = 0 := by
  unfold mass
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [funext_iff]

theorem mass_pos (hz : NoOtherZeros i s) (he : ¬ ∃ p : Y, i.val.base p = x) (hu : x ∈ U) :
    0 < mass s u x := by
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact fun h => he (hz x U u hu ((mass_zero s u).mp h.symm))

theorem good (hu : x ∈ U) (j : Fin r) : AX.Good (fun z => components s u z j) x :=
  Atlas.extend_good (A := AX) (W := U) (val u le_rfl (resM le_top (s j))) hu

theorem mass_smooth (hu : x ∈ U) : AX.RealCAt ∞ (mass s u) x :=
  bergman_smooth (f := fun j z => components s u z j) (good s u hu)

variable {L : HolBundle.Object AX 1} (e : M ≅ L.sheaf) (h : L.data.Metric)

def localFrame (a : Frame M U) : L.data.Frame U := hol L (move e.symm a)

def length (a : Frame M U) : X → ℝ := size L h (localFrame e a)

theorem length_change (hu : x ∈ U) (hv : x ∈ V) :
    length e h v x = ‖ratio u v x‖ ^ 2 * length e h u x := by
  let a := L.data.display (AX.chart x) (AX.admits_chart x) (localFrame e u)
  let b := L.data.display (AX.chart x) (AX.admits_chart x) (localFrame e v)
  have r : a.coefficient b 0 0 x = ratio u v x := by
    change (localFrame e u).read x ((localFrame e v).write x (Pi.single 0 1)) 0 = _
    unfold localFrame
    rw [change L _ _ hu hv]
    let z : ↥(U ⊓ V) := ⟨x,hu,hv⟩
    rw [ratio_val _ _ z,ratio_val u v z,move_coeff]
  exact (h.lengthSq_change a b ⟨AX.mem x,hu⟩).trans (by rw [r]; rfl)

theorem total_change (hu : x ∈ U) (hv : x ∈ V) :
    length e h u x * mass s u x = length e h v x * mass s v x := by
  rw [length_change u v e h hu hv,mass_change s u v hu hv]
  ring

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.mass_change
#print axioms KT3.CI.Semi.mass_zero
#print axioms KT3.CI.Semi.mass_pos
#print axioms KT3.CI.Semi.good
#print axioms KT3.CI.Semi.mass_smooth
#print axioms KT3.CI.Semi.length_change
#print axioms KT3.CI.Semi.total_change
