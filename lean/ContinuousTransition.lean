module

public import BorelFrames

/-! # Continuity of frame rotations from a pointwise transition law

At each point the rotation is determined by the image of the unit vector.
Compactness of the unit circle upgrades this uniqueness to continuity.
-/

@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

namespace ANNS.FiberRotation

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {e f : Y × ℂ → Z} {u : Y → ℂ} {S : Set Y}

theorem continuous_factor (he : ∀ y ∈ S, ∀ z : ℂ, ContinuousAt e (y,z))
    (hf : ∀ y ∈ S, ContinuousAt f (y,1)) (hi : Injective e)
    (hn : ∀ y ∈ S, ‖u y‖ = 1) (hu : ∀ y ∈ S, f (y,1) = e (y,u y)) :
    ContinuousOn u S := by
  intro y hy
  refine tendsto_def.mpr ?_
  intro V hV
  obtain ⟨O,hOV,hO,hm⟩ := mem_nhds_iff.mp hV
  let K := Metric.sphere (0:ℂ) 1 \ O
  have hk : IsCompact K := (isCompact_sphere _ _).diff hO
  let W := {w : Y × ℂ | f (w.1,1) ≠ e w}
  have hs : ({y} : Set Y) ×ˢ K ⊆ interior W := by
    rintro ⟨y',z⟩ ⟨rfl : y' = y,hz⟩
    have hne : f (y',1) ≠ e (y',z) := by
      rw [hu _ hy]
      intro h
      exact hz.2 ((congrArg Prod.snd (hi h)) ▸ hm)
    have hc : ContinuousAt (fun w : Y × ℂ => (f (w.1,1),e w)) (y',z) :=
      ((hf _ hy).comp (f := fun w : Y × ℂ => (w.1,1))
        (continuous_fst.prodMk continuous_const).continuousAt).prodMk (he _ hy z)
    have hopen : IsOpen {w : Z × Z | w.1 ≠ w.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl
    exact mem_interior_iff_mem_nhds.mpr (hc.preimage_mem_nhds (hopen.mem_nhds hne))
  obtain ⟨U,T,ho,_,hU,hT,hUT⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hU rfl))]
    with x hx hxU
  apply hOV
  by_contra h
  have hK : u x ∈ K := ⟨by simpa using hn x hx,h⟩
  exact (show f (x,1) ≠ e (x,u x) from interior_subset
    (hUT (show (x,u x) ∈ U ×ˢ T from ⟨hxU,hT hK⟩))) (hu _ hx)

end ANNS.FiberRotation
#print axioms ANNS.FiberRotation.continuous_factor
