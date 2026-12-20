module

public import LevelOrientation

/-! # Regular level sets in the embedded boundary Stokes theorem -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600

namespace ANNS.EmbeddedBoundary
open BoxFormStokes
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {x : M}


namespace PositiveAtlas
variable (R : PositiveAtlas E M n) {u : M → ℝ}

theorem restrict (a : Box E M n) (hx : x ∈ a.e.source)
    (h : ∀ᶠ y in 𝓝 x, (0 ≤ u y ↔ 0 ≤ a.e y 0) ∧ (u y = 0 ↔ a.e y 0 = 0) ∧
      (u y = 0 → (fun z => a.e z 0) =ᶠ[𝓝 y] u)) :
    Nonempty (LevelChart R u x) := by
  have hs : ∃ s : ℝ, |s| = 1 ∧ 0 < s * a.jac (R.ref x) x := by
    rcases lt_or_gt_of_ne (a.jac_ne (R.ref x) hx (R.mem x)) with hn|hp
    · exact ⟨-1,by simp,by simpa using hn⟩
    · exact ⟨1,abs_one,by simpa using hp⟩
  obtain ⟨s,hs,hp⟩ := hs
  have ht := (continuousAt_const.mul (a.jac_continuous (R.ref x) hx (R.mem x))).eventually
    (Ioi_mem_nhds hp)
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp
    (((h.and ht).and ((R.ref x).e.open_source.eventually_mem (R.mem x))).and
      (a.e.open_source.eventually_mem hx))
  let b : Box E M n := ⟨a.e.restr U,a.fwd.mono (fun _ h => h.1),a.inv.mono (fun _ h => h.1)⟩
  have hb {y : M} (hy : y ∈ b.e.source) : y ∈ U := interior_subset hy.2
  exact ⟨⟨b,⟨hx,ho.interior_eq.symm ▸ hm⟩,fun _ hy => (hU (hb hy)).1.2,s,hs,
    fun _ hy => (hU (hb hy)).1.1.2,fun _ hy => (hU (hb hy)).1.1.1.1,
    fun _ hy => (hU (hb hy)).1.1.1.2.1,fun _ hy => (hU (hb hy)).1.1.1.2.2⟩⟩

theorem away (hu : Continuous u) (hx : u x ≠ 0) : Nonempty (LevelChart R u x) := by
  let a := R.ref x
  let w : Model n := a.e x - fun _ => u x
  let b : Box E M n :=
    ⟨a.e.transHomeomorph (Homeomorph.subRight w),
      (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn a.fwd,
      a.inv.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn (fun _ h => h)⟩
  have he : b.e x 0 = u x := by
    change a.e x 0 - (a.e x 0 - u x) = u x
    ring
  have hv : ContinuousAt (fun z => b.e z 0) x := (continuous_apply 0).continuousAt.comp (b.e.continuousAt (R.mem x))
  apply R.restrict b (R.mem x)
  rcases lt_or_gt_of_ne hx with hn|hp
  · filter_upwards [hu.continuousAt.eventually (Iio_mem_nhds hn),
      hv.eventually (Iio_mem_nhds (he.trans_lt hn))] with y hy hz
    exact ⟨iff_of_false (not_le.mpr hy) (not_le.mpr hz),iff_of_false (ne_of_lt hy) (ne_of_lt hz),
      fun h => False.elim (ne_of_lt hy h)⟩
  · filter_upwards [hu.continuousAt.eventually (Ioi_mem_nhds hp),
      hv.eventually (Ioi_mem_nhds (hp.trans_eq he.symm))] with y hy hz
    exact ⟨iff_of_true (le_of_lt hy) (le_of_lt hz),iff_of_false (ne_of_gt hy) (ne_of_gt hz),
      fun h => False.elim (ne_of_gt hy h)⟩

open SmoothSlices

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

def RegularAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (u : M → ℝ) (x : M) : Prop :=
  (∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u U) ∧
  Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u x)

theorem at_level (hx : u x = 0) (hr : RegularAt E u x)
    (hd : Module.finrank ℝ E = n+1) : Nonempty (LevelChart R u x) := by
  obtain ⟨⟨U,ho,hm,hs⟩,hr⟩ := hr
  obtain ⟨g,hg,_,he⟩ := ManifoldSmoothGerms.exists_global ho hs hm
  have h : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) g x) := by rwa [he.mfderiv_eq]
  obtain ⟨P⟩ := projection_exists hg x h
  let L : FiberModel E ℝ ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [FiberModel,hd])
  let B := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L).trans
    (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) ↦ ℝ)).toContinuousLinearEquiv
  obtain ⟨h₁,h₂⟩ := linear_chart P.smooth P.inverse B
  let a : Box E M n := ⟨P.box.transHomeomorph B.toHomeomorph,h₁,h₂⟩
  have ea : (fun z => a.e z 0) =ᶠ[𝓝 x] u := by
    filter_upwards [he,P.box.open_source.eventually_mem P.mem] with y hy hy'
    change (P.box y).1 = u y
    rw [P.proj y hy']
    change g y - g x = u y
    rw [hy,he.eq_of_nhds,hx,sub_zero]
  apply R.restrict a P.mem
  filter_upwards [ea, eventually_eventually_nhds.mpr ea] with y h₃ h₄
  exact ⟨by rw [show a.e y 0 = _ from h₃],by rw [show a.e y 0 = _ from h₃],fun _ => h₄⟩

theorem level_cover (hu : Continuous u) (hr : ∀ x, u x = 0 → RegularAt E u x)
    (hd : Module.finrank ℝ E = n+1) (x : M) : Nonempty (LevelChart R u x) := by
  by_cases hx : u x = 0
  · exact R.at_level hx (hr x hx) hd
  exact R.away hu hx

end PositiveAtlas
end ANNS.EmbeddedBoundary
#print axioms ANNS.EmbeddedBoundary.PositiveAtlas.level_cover
