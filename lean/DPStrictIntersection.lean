import DPStrictClosure
import DPStrictDirection

/-! # §2.1. The intersection of the strict transforms is the strict transform of the curve -/
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X} {r m : ℕ}

variable [T1Space X] (c : Center A p r)
    (e f : ProjectiveAtlas.Frame (H (r+1)) r)
    {w : X → H r} {z : c.space}

variable {S T : Set X} {D : Fin r → Set X}

theorem transform_closed (S : Set X) : IsClosed (transform c S) := isClosed_closure

theorem off_iff (hS : IsClosed S) (hz : c.proj z ≠ p) :
    z ∈ transform c S ↔ c.proj z ∈ S :=
  ⟨fun h => closure_minimal (s := {y | c.proj y ≠ p ∧ c.proj y ∈ S}) (fun _ hy => hy.2) (hS.preimage c.regular.continuous) h,
    fun h => subset_closure ⟨hz,h⟩⟩

theorem congr (hz : z ∈ c.inner.source)
    (h : ∀ x ∈ c.e.source, x ∈ S ↔ x ∈ T) :
    z ∈ transform c S ↔ z ∈ transform c T := by
  unfold transform
  rw [mem_closure_iff_frequently,mem_closure_iff_frequently]
  constructor
  · intro hh hn
    apply hh
    filter_upwards [c.inner.open_source.eventually_mem hz,hn] with y hy hy'
    exact fun a => hy' ⟨a.1,(h _ (c.in_inner.mp hy)).mp a.2⟩
  intro hh hn
  apply hh
  filter_upwards [c.inner.open_source.eventually_mem hz,hn] with y hy hy'
  exact fun a => hy' ⟨a.1,(h _ (c.in_inner.mp hy)).mpr a.2⟩

theorem curve_iff (hw : Adapted c e w) (hz : z ∈ (patch c f).source)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0) :
    z ∈ transform c S ↔ equations c e f z = 0 := by
  rw [congr c (T := {x | w x = 0}) hz.1 hS]
  exact transform_iff c e f (ContinuousLinearMap.id ℂ (H r)) hw hz

theorem divisor_iff (hw : Adapted c e w) (hz : z ∈ (patch c f).source)
    (hD : ∀ x ∈ c.e.source, ∀ j, x ∈ D j ↔ w x j = 0) (j : Fin r) :
    z ∈ transform c (D j) ↔ equations c e f z j = 0 := by
  have h (x : X) (hx : x ∈ c.e.source) : x ∈ D j ↔ w x j = 0 := hD x hx j
  rw [congr c (T := {x | w x j = 0}) hz.1 h]
  exact transform_iff c e f (ContinuousLinearMap.proj j) hw hz

omit [T1Space X] in
theorem shared (hD : ∀ x ∈ c.e.source, ∀ j, x ∈ D j ↔ w x j = 0) :
    ∀ x ∈ c.e.source, x ∈ ⋂ j, D j ↔ w x = 0 := by
  intro x hx
  rw [mem_iInter,funext_iff]
  exact forall_congr' (hD x hx)

theorem intersection (hw : Adapted c e w) (hd : ∀ j, IsClosed (D j))
    (hD : ∀ x ∈ c.e.source, ∀ j, x ∈ D j ↔ w x j = 0) :
    (⋂ j, transform c (D j)) = transform c (⋂ j, D j) := by
  ext y
  rw [mem_iInter]
  by_cases hy : c.proj y ≠ p
  · rw [off_iff c (isClosed_iInter hd) hy,mem_iInter]
    exact forall_congr' fun j => off_iff c (hd j) hy
  have hi : y ∈ c.inner.source := c.in_inner.mpr ((not_not.mp hy).symm ▸ c.mem)
  obtain ⟨d,hy'⟩ := cover_inner c hi
  rw [curve_iff c e d hw hy' (shared c hD),funext_iff]
  exact forall_congr' (divisor_iff c e d hw hy' hD)

theorem unique_above (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0) (hz : c.proj z = p) :
    z ∈ transform c S ↔ z = c.exceptional (point e 0) := by
  obtain ⟨d,hd⟩ := cover_inner c (z := z) (c.in_inner.mpr (hz.symm ▸ c.mem))
  exact (curve_iff c e d hw hd hS).trans (exceptional_point c e d hd hz)

theorem on_axis (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0) (hz : z ∈ c.inner.source)
    (h : z ∈ transform c S) : z ∈ (patch c e).source := by
  obtain ⟨d,hd⟩ := cover_inner c hz
  exact meeting c e d hd ((curve_iff c e d hw hd hS).mp h)

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.transform_closed
#print axioms KT3.CI.DP.Strict.off_iff
#print axioms KT3.CI.DP.Strict.congr
#print axioms KT3.CI.DP.Strict.curve_iff
#print axioms KT3.CI.DP.Strict.divisor_iff
#print axioms KT3.CI.DP.Strict.shared
#print axioms KT3.CI.DP.Strict.intersection
#print axioms KT3.CI.DP.Strict.unique_above
#print axioms KT3.CI.DP.Strict.on_axis
