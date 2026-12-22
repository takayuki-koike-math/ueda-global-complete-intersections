import SemiPaste
import SemiMetric

/-! # The pasted metric is semipositive everywhere and flat near the common zeros -/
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

namespace Patches
variable (D : Patches i M) (s : Fin r → Frame.sec M ⊤) {L : HolBundle.Object AX 1}
    (e : M ≅ L.sheaf) (h : L.data.Metric)

variable {T : Set X} {a : ℝ} {f : X → ℝ}

theorem local_weight (b : AX.Pure n) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (hf : ∀ {U : Opens X} (u : Frame M U) (z : X), z ∈ U →
       f z = length e h u z * mass s u z)
    (hop : IsOpen T) (ht : ∀ p, i.val.base p ∈ T) (sub : closure T ⊆ (D.region : Set X))
    (pos : 0 < a) (low : ∀ y ∈ closure T, y ∉ T → a / 2 < D.total s y) (z : X) :
    LocalWeight e h b (D.correction s e h T a f) z := by
  by_cases hT : z ∈ T
  · obtain ⟨p,hp⟩ := Opens.mem_iSup.mp (show z ∈ D.region from sub (subset_closure hT))
    let F := fun j y => components s (D.u p) y j
    refine ⟨D.G p,D.u p,upperLog kernel a ∘ mass s (D.u p),hp,
      cutoff_smooth a (f := F) (good s _ hp),cutoff_levi b a (f := F) (good s _ hp),?_⟩
    filter_upwards [hop.eventually_mem hT,(D.G p).isOpen.eventually_mem hp] with y hy hy'
    exact D.inside s e h hy hy'
  obtain ⟨V,hv,⟨v⟩⟩ := local_section_frame hM z
  have hm : 0 < mass s v z := mass_pos s v hz (by rintro ⟨p,rfl⟩; exact hT (ht p)) hv
  let F := fun j y => components s v y j
  refine ⟨V,v,Real.log ∘ mass s v,hv,smooth_log (mass_smooth s v hv) hm,
    bergman_levi b (f := F) (good s v hv) hm,?_⟩
  filter_upwards [D.outside s e h hf sub pos low hT, V.isOpen.eventually_mem hv,
    (mass_smooth s v hv).continuousAt.eventually (lt_mem_nhds hm)] with y hy hy' hp
  have hu : 0 < length e h v y := size_pos L h (localFrame e v) hy'
  rw [hy,Function.comp_apply,hf v y hy',Real.log_mul hu.ne' hp.ne']
  rfl

theorem flat_weight (b : AX.Pure n) (hop : IsOpen T) (ht : ∀ p, i.val.base p ∈ T)
    (hφ : AX.RealCOn ∞ (D.correction s e h T a f) Set.univ)
    (p : Y) (zero : components s (D.u p) (i.val.base p) = 0) :
    ∀ᶠ z in 𝓝 (show X from i.val.base p), centralCurvature (LineWeights.shift h hφ) b z = 0 := by
  let U := D.G p
  let c := Real.exp (threshold a - 3)
  have hl : mass s (D.u p) (i.val.base p) < c := by
    rw [(mass_zero s _).mpr zero]
    exact Real.exp_pos _
  have hv : ∀ᶠ z in 𝓝 (show X from i.val.base p),
      D.correction s e h T a f z = Real.log (length e h (D.u p) z) + threshold a := by
    filter_upwards [hop.eventually_mem (ht p),U.isOpen.eventually_mem (D.center p),
      (mass_smooth s _ (D.center p)).continuousAt.eventually (gt_mem_nhds hl)] with z hz hu hl'
    rw [D.inside s e h hz hu,upper_small kernel a hl']
  filter_upwards [U.isOpen.eventually_mem (D.center p),eventually_eventually_nhds.mpr hv]
    with z hz he
  exact (shift_curvature e h (D.u p) b hφ hz (w := fun _ => threshold a) he).trans
    (levi_const b z _)

end Patches

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.Patches.local_weight
#print axioms KT3.CI.Semi.Patches.flat_weight
