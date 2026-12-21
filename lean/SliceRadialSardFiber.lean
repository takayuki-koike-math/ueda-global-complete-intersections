import SliceAtlasSardBase

/-! # Critical values in coordinates with one prescribed output

If the second output is the last coordinate of the source, the
derivative is block triangular. A compact critical image with interior
would contain an open subset in a single fiber, contrary to the
induction hypothesis in dimension one less.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI.Sard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {n m l b : ℕ}

variable {G : H l × H 1 → H b × H 1} {K : Set (H l × H 1)}

theorem fiber_critical {u : H l} {t : H 1}
    (ha : AnalyticAt ℂ G (u,t))
    (hs : ∀ᶠ z in 𝓝 (u,t), (G z).2 = z.2)
    (hc : ¬ Function.Surjective (fderiv ℂ G (u,t))) :
    ¬ Function.Surjective (fderiv ℂ (fun z => (G (z,t)).1) u) := by
  let D := fderiv ℂ G (u,t)
  have hd : HasFDerivAt G D (u,t) := ha.differentiableAt.hasFDerivAt
  have h₂ : HasFDerivAt (fun z => (G z).2) (ContinuousLinearMap.snd ℂ (H l) (H 1))
      (u,t) :=
    (ContinuousLinearMap.snd ℂ (H l) (H 1)).hasFDerivAt.congr_of_eventuallyEq hs
  have eq (x : H l × H 1) : (D x).2 = x.2 := DFunLike.congr_fun (hd.snd.unique h₂) x
  have h₁ := hd.fst.comp u (hasFDerivAt_prodMk_left (𝕜 := ℂ) u t)
  intro h
  apply hc
  rintro ⟨a,s⟩
  obtain ⟨z,hz⟩ := h (a - (D (0,s)).1)
  have he : (D (z,0)).1 = a - (D (0,s)).1 :=
    (DFunLike.congr_fun h₁.fderiv.symm z).trans hz
  refine ⟨(z,0)+(0,s),Prod.ext ?_ ?_⟩
  · change (D ((z,0)+(0,s))).1 = a
    rw [map_add,Prod.fst_add,he,sub_add_cancel]
  · exact (eq _).trans (zero_add s)

theorem fiber_thin (ih : Thin l b) (hk : IsCompact K) (ha : AnalyticOnNhd ℂ G K)
    (hs : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, (G z).2 = z.2)
    (hc : ∀ y ∈ K, ¬ Function.Surjective (fderiv ℂ G y)) :
    interior (G '' K) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,t⟩ hat
  let S := Prod.fst '' (K ∩ Prod.snd ⁻¹' {t})
  have hS : IsCompact S :=
    (hk.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  have hmem (z : H l) (hz : z ∈ S) : (z,t) ∈ K := by
    obtain ⟨⟨y,s⟩,⟨hy,hs'⟩,he⟩ := hz
    change s = t at hs'
    change y = z at he
    rwa [← he,← hs']
  let f : H l → H b := fun z => (G (z,t)).1
  have h₀ : interior (f '' S) = ∅ := by
    refine ih f S hS (fun z hz => ?_) (fun z hz => ?_)
    · exact analyticAt_fst.comp ((ha _ (hmem _ hz)).comp (f := fun z : H l => (z,t))
        (analyticAt_id.prod analyticAt_const))
    · exact fiber_critical (ha _ (hmem _ hz)) (hs _ (hmem _ hz)) (hc _ (hmem _ hz))
  have h₁ : a ∈ interior (f '' S) := by
    rw [mem_interior_iff_mem_nhds]
    have ht : ContinuousAt (fun x : H b => (x,t)) a := continuousAt_id.prodMk_nhds
      continuousAt_const
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp hat)] with x hx
    obtain ⟨⟨y,s⟩,hy,he⟩ := hx
    change G (y,s) = (x,t) at he
    have he' : s = t := ((hs _ hy).self_of_nhds).symm.trans (congrArg Prod.snd he)
    subst s
    exact ⟨y,⟨(y,t),⟨hy,rfl⟩,rfl⟩,congrArg Prod.fst he⟩
  rw [h₀] at h₁
  exact h₁

end KT3.CI.Sard
end

#print axioms KT3.CI.Sard.fiber_critical
#print axioms KT3.CI.Sard.fiber_thin
