import DPGenericDual

/-! # §2.2. An isolated regular fibre has dimension zero -/
open Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

namespace KT3.CI.DP.Down
noncomputable section
namespace Bertini

/-- Adding a coordinate separating a kernel vector would make the augmented
map a submersion. Its image on the fibre would then contain an open set. -/
theorem isolated_dimension {N m : ℕ} {f : H N → H m} {y : H N}
    (ha : AnalyticAt ℂ f y) (hs : Function.Surjective (fderiv ℂ f y))
    (hi : ∀ᶠ z in 𝓝 y, f z = f y → z = y) : m = N := by
  let D := fderiv ℂ f y
  have he : Function.Injective D := by
    intro u v huv
    by_contra hn
    obtain ⟨i,hv⟩ : ∃ i, u i ≠ v i := by
      by_contra! h
      exact hn (funext h)
    let p : H N →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hp : p (u-v) ≠ 0 := sub_ne_zero.mpr hv
    have hk : D (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have ho : Function.Surjective (D.prod p) := by
      rintro ⟨w,t⟩
      obtain ⟨x,hx⟩ := hs w
      change D x = w at hx
      refine ⟨x + ((t-p x) / p (u-v)) • (u-v),Prod.ext ?_ ?_⟩
      · change D _ = w
        rw [map_add,hx,map_smul,hk,smul_zero,add_zero]
      change p _ = t
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp,add_sub_cancel]
    let F : H N → H m × ℂ := fun x => (f x,p x)
    have hd : HasStrictFDerivAt F (D.prod p) y :=
      ha.hasStrictFDerivAt.prodMk p.hasStrictFDerivAt
    have hm := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr ho)
    have hm' : ∀ᶠ a in 𝓝 (F y), a.1 = f y → a.2 = p y := by
      rw [← hm,eventually_map]
      filter_upwards [hi] with z hz
      exact fun h => congrArg p (hz h)
    have ht : Tendsto (fun t : ℂ => (f y,t)) (𝓝[≠] (p y)) (𝓝 (F y)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht',ht''⟩ := ((show ∀ᶠ t in 𝓝[≠] (p y), t ≠ p y from self_mem_nhdsWithin).and
      (ht.eventually hm')).exists
    exact ht' (ht'' rfl)
  let e := LinearEquiv.ofBijective D.toLinearMap ⟨he,hs⟩
  simpa [H] using e.finrank_eq.symm

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.isolated_dimension
