import KahlerOne
import ANNS.ChapterIII.AdjunctionDifferential

/-! # Cotangent pullback along a map regular off the center -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent HolBundle HolBundle.Presentation
open AnalyticGeometry.Adjunction
open KT3.KahlerOne
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section
variable {X Y : TopCat.{0}} {A : Atlas X} {B : Atlas Y} {n m : ℕ}
    (a : A.Pure n) (b : B.Pure m) (F : Y → X) {y : Y} {p : Y} {q : X}

open Atlas

/-- The tangent map is only used at points where F is regular. -/
def tangentAt (z : Y) : (TA b).V z →ₗ[ℂ] (TA a).V (F z) :=
  ((TA a).data.write (F z) (F z)).comp
    ((mapD a b F z (F z) z).toLinearMap.comp ((TA b).data.read z z))

theorem tangent_coord (f : B.RegularAt A F y)
    (hp : y ∈ (b.coord p).source) (hq : F y ∈ (a.coord q).source) (v : H m) :
    (TA a).data.read q (F y) (tangentAt a b F y ((TA b).data.write p y v)) =
      mapD a b F p q y v := by
  have h₁ := (coordinates (b.admitted p) (a.admitted q) hp hq).mp f
  have h₂ := (coordinates (b.admitted y) (a.admitted (F y)) (b.mem y) (a.mem _)).mp f
  have h₄ := (coordinates (b.admitted p) (b.admitted y) hp (b.mem y)).mp (B.identity y)
  have h₃ := (coordinates (a.admitted q) (a.admitted (F y)) hq (a.mem _)).mp (A.identity (F y))
  have e₁ := Chart.deriv_comp h₂ h₄ hp (b.mem y)
  have e₂ := Chart.deriv_comp h₃ h₁ hp hq
  have u := e₁.symm.trans e₂
  unfold tangentAt
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  rw [← (TA b).data.transition_apply (i := y) (j := p) (b.mem y) hp,
      Tangent.coordinate b p y hp (b.mem y)]
  have hv : mapD a b F y (F y) y (b.velocity p y y v) =
      a.velocity q (F y) (F y) (mapD a b F p q y v) := DFunLike.congr_fun u v
  rw [hv,← Tangent.coordinate a q (F y) hq (a.mem _),
    (TA a).data.transition_apply (i := F y) (j := q) (a.mem _) hq,
    (TA a).data.write_read (i := F y) (a.mem _),(TA a).data.read_write (i := q) hq]

def back (s : HolOne a) (z : Y) : (Tangent.cotangent b).V z :=
  LinearMap.comp (s.val ⟨F z,trivial⟩) (tangentAt a b F z)

theorem back_good (s : HolOne a) (f : ∀ᶠ z in 𝓝 y, B.RegularAt A F z) :
    (Tangent.cotangent b).data.Good (back a b F s) y := by
  let p := y
  let q := F y
  have hp : y ∈ (b.coord p).source := b.mem y
  have hq : F y ∈ (a.coord q).source := a.mem _
  have hf := f.self_of_nhds
  have hs : (Tangent.cotangent a).data.Good (fun z => s.val ⟨z,trivial⟩) (F y) :=
    ((Tangent.cotangent a).data.section_criterion s.val _ (fun _ => rfl)).mp s.property _ trivial
  have ht := (Dual.good_iff (TA a).data (i := q) hq _).mp hs
  have hd : B.Good (mapD a b F p q) y :=
    (good_chart (b.admitted p) hp).postcomp
      ((coordinates (b.admitted p) (a.admitted q) hp hq).mp hf).2.fderiv
  apply (Dual.good_iff (TA b).data (i := p) hp _).mpr
  apply ((ht.comp hf).clm_comp hd).congr
  filter_upwards [f,(b.coord p).open_source.eventually_mem hp,
    hf.1.eventually ((a.coord q).open_source.eventually_mem hq)] with z hz hp' hq'
  apply ContinuousLinearMap.ext
  intro v
  let w : Module.Dual ℂ ((TA a).V (F z)) := s.val ⟨F z,trivial⟩
  change w ((TA a).data.write q (F z) (mapD a b F p q z v)) =
    w (tangentAt a b F z ((TA b).data.write p z v))
  rw [← tangent_coord a b F hz hp' hq' v,(TA a).data.write_read (i := q) hq']

end
end KT3.CI.DP
#print axioms KT3.CI.DP.tangent_coord
#print axioms KT3.CI.DP.back_good
