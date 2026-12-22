import FlatFrameDisplay
import FlatSmallParameters

/-! # §2.2. Frames and the Picard class in all dimensions -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Picard AnalyticGeometry.Picard.Torus
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8500
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Deformation
noncomputable section

open KT3.KahlerOne KT3.LaurentFamily
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {n q : ℕ}

/-- A smooth unit frame with connection form conjugate eta minus eta.
The positive dimensional predicate permits arbitrary smooth coefficients.
In dimension zero there is just the constant unit frame. -/
def FrameEquation : {d : ℕ} → {c : A.Pure d} → (m : Fundamental.Metric c) →
    HolBundle.Object A 1 → Space m → Prop
  | 0, _, _, L, a => a = 0 ∧ HasFrames L (zeroPotential (fun _ : Unit => (⊤ : Opens X)))
  | _+1, _, m, L, a => SmoothFrame m L a

/-- The full pair of operator identities in a single frame. -/
def Formulas : {d : ℕ} → {c : A.Pure d} → (m : Fundamental.Metric c) →
    HolBundle.Object A 1 → Space m → Prop
  | 0, c, _, L, a => a = 0 ∧ HasFrames L (zeroPotential (fun _ : Unit => (⊤ : Opens X))) ∧
      PointFormulas c (fun _ : Unit => ⊤)
  | _+1, _, m, L, a => Displayed m L a

attribute [local instance] picTopology
variable [MeasurableSpace X] [BorelSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hk : g.Kahler)

theorem frame_class (L : HolBundle.Object A 1) (a : Space g) :
    (FrameEquation g L a ↔ (parameter g hk a).val = Line.cl L) ∧
    (Formulas g L a ↔ (parameter g hk a).val = Line.cl L) := by
  cases n with
  | zero =>
    have cov : iSup (fun _ : Unit => (⊤ : Opens X)) = ⊤ := by simp
    have H := has_frames_iff L cov (zeroPotential _)
    rw [zero_class,map_zero] at H
    rw [point_zero g a,parameter_zero]
    change (_ ↔ 0 = Line.cl L) ∧ (_ ↔ 0 = Line.cl L)
    exact ⟨⟨fun h => H.mp h.2,fun h => ⟨rfl,H.mpr h⟩⟩,
      ⟨fun h => H.mp h.2.1,fun h => ⟨rfl,H.mpr h,point_formulas b _⟩⟩⟩
  | succ q =>
    have hd := display_of_class g L a hk
    have hc := class_of_smooth g L a hk
    have hs := smooth_of_displayed g L a
    exact ⟨⟨hc,fun h => hs (hd h)⟩,⟨fun h => hc (hs h),hd⟩⟩

theorem representative (a : Space g) :
    ∃ L : HolBundle.Object A 1, Line.cl L = (parameter g hk a).val ∧ Formulas g L a := by
  let L := FlatPicard.realize A (CLPT.gauge (X := X) g hk a)
  have he : Line.cl L = (parameter g hk a).val :=
    (FlatPicard.realize_class A _).trans (parameter_class g hk a).symm
  exact ⟨L,he,(frame_class g hk L a).2.mpr he.symm⟩

end
end KT3.CI.Deformation
#print axioms KT3.CI.Deformation.frame_class
#print axioms KT3.CI.Deformation.representative
