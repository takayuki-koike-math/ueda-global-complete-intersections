import SliceLocusCritical
import SliceAtlasSardTopology

/-! # From the compact critical-image theorem to a manifold regular-value theorem -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

namespace Sard

theorem Thin.critical_meagre (hs : Thin N r) {F : H N → H r} {K : Set (H N)}
    (hk : IsCompact K) (hf : AnalyticOnNhd ℂ F K) :
    IsMeagre (F '' {z ∈ K | ¬ Function.Surjective (fderiv ℂ F z)}) := by
  let C := {z ∈ K | ¬ Function.Surjective (fderiv ℂ F z)}
  have hC : IsClosed C := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    by_cases hz' : z ∈ K
    · have hd := ((hf z hz').contDiffAt (n := 1)).continuousAt_fderiv (by simp)
      have hu : Function.Surjective (fderiv ℂ F z) := by
        by_contra hu
        exact hz ⟨hz',hu⟩
      filter_upwards [eventually_surj hd hu] with w hw
      exact fun hh => hh.2 hw
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hz'] with w hw
    exact fun hh => hw hh.1
  have hsub : C ⊆ K := fun _ h => h.1
  have hc := hk.of_isClosed_subset hC hsub
  have ha := hf.mono hsub
  have hn : IsNowhereDense (F '' C) := by
    rw [IsNowhereDense,(hc.image_of_continuousOn ha.continuousOn).isClosed.closure_eq]
    exact hs F C hc ha fun _ h => h.2
  exact hn.isMeagre

/-- Countably many compact coordinate neighborhoods suffice, even when
the domain is an open subset with no global compactness assumption. -/
theorem Thin.critical_values [SecondCountableTopology X] (hs : Thin N r)
    (bx : AX.Pure N) {D : Set X} {f : X → H r}
    (hf : ∀ x ∈ D, AX.Good f x) :
    IsMeagre (f '' {x ∈ D | ¬ Function.Surjective
      (fderiv ℂ (f ∘ (bx.coord x).symm) (bx.coord x x))}) := by
  apply local_meagre
  rintro x ⟨hx,_⟩
  let c := bx.coord x
  have hc : x ∈ c.source := bx.mem x
  let F := f ∘ c.symm
  have ha : AnalyticAt ℂ F (c x) :=
    (Atlas.good_iff (bx.admitted x) hc).mp (hf x hx)
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha.eventually_analyticAt
  have han : AnalyticOnNhd ℂ F (Metric.closedBall (c x) ρ) := fun _ hz => hb hz
  have hm := hs.critical_meagre (isCompact_closedBall _ _) han
  refine ⟨c.source ∩ c ⁻¹' Metric.closedBall (c x) ρ,inter_mem (c.open_source.mem_nhds hc)
    ((c.continuousAt hc) (Metric.closedBall_mem_nhds _ hρ)),hm.mono ?_⟩
  rintro _ ⟨y,⟨⟨hy,hn⟩,hcy,hby⟩,rfl⟩
  refine ⟨c y,⟨hby,fun h => hn ?_⟩,congrArg f (c.left_inv hcy)⟩
  change Function.Surjective (fderiv ℂ (f ∘ c.symm) (c y)) at h
  rw [chart_derivative (n := N) (c := c) (bx.admitted x) (bx.admitted y) hcy (bx.mem y)
    (hf y hy)] at h
  intro w
  obtain ⟨z,hz⟩ := h w
  exact ⟨_,hz⟩

end Sard

/-- The only analytic input here is the compact critical-image theorem. -/
theorem dense_regular_of_thin [SecondCountableTopology X]
    {i : A.object ⟶ AX.object} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (n+(r+1))}
    (ht : Sard.Thin (n+(r+1)) r) (h : IsTransverse i bx s)
    (hz : ∀ (x : X) (U : Opens X) (a : Frame M U), x ∈ U → components s a x = 0 →
      ∃ p : Y, i.val.base p = x) :
    Dense {v | Regular bx s v} := by
  have hm := ht.critical_values bx (fun _ hx => affineRatio_good s hx)
  rw [critical_values_eq h hz] at hm
  have hd := dense_of_mem_residual hm
  rwa [compl_compl] at hd

end KT3.CI
end
#print axioms KT3.CI.Sard.Thin.critical_meagre
#print axioms KT3.CI.Sard.Thin.critical_values
#print axioms KT3.CI.dense_regular_of_thin
