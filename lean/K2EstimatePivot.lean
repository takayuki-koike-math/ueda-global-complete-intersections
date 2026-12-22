import ANNS.ChapterIII.UedaConnectedGauge

/-! # Parallel section of a trivial character with a prescribed value -/
open CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {Y : TopCat.{0}} {J : Type} {U : J → Opens Y} {N : Edges U Torus}

open Transition.FlatClass

/-- The cover can have disconnected members. The section is locally
constant, with prescribed value one on the marked sheet at the base point. -/
theorem pivot_section (cov : iSup U = ⊤) (closed : Cech.Closed N)
    (zero : Cech.classOf cov N closed = 0) {j : J} {p : Y} (_hj : p ∈ U j) :
    ∃ a : J → Y → ℂ, (∀ k y, y ∈ U k → ∀ᶠ z in 𝓝 y, a k z = a k y) ∧
      (∀ k l y, y ∈ U k → y ∈ U l → transition N k l y * a l y = a k y) ∧ a j p = 1 := by
  have hc : cl N closed = 0 := by
    apply degree_one_inj _ cov
    rw [map_zero]
    exact zero
  obtain ⟨v,hv⟩ := (cl_zero_iff N closed).mp hc
  let a (k : J) (y : Y) := ((vertex v j p / vertex v k y : Circle) : ℂ)
  refine ⟨a,?_,?_,by simp [a]⟩
  · intro k y hy
    let W := {z : U k | vertex v k z = vertex v k y}
    have ho : IsOpen W := vertex_local v k {vertex v k y}
    have hw := (U k).isOpen.isOpenMap_subtypeVal W ho
    filter_upwards [hw.mem_nhds (show y ∈ Subtype.val '' W from ⟨⟨y,hy⟩,rfl,rfl⟩)] with z hz
    obtain ⟨z,hz,rfl⟩ := hz
    change vertex v k z = vertex v k y at hz
    unfold a
    rw [hz]
  intro k l y hk hl
  have hy : y ∈ meet U ![k,l] := by
    intro t
    fin_cases t
    · exact hk
    exact hl
  have e := vertex_delta v ![k,l] ⟨y,hy⟩
  rw [hv] at e
  rw [transition,Transition.value,dite_eq_left hy]
  change ((N ![k,l]).val ⟨y,hy⟩).toMul.val * a l y = a k y
  rw [e]
  change (((vertex v l y / vertex v k y) * (vertex v j p / vertex v l y) : Circle) : ℂ) =
    ((vertex v j p / vertex v k y : Circle) : ℂ)
  congr 1
  rw [mul_comm,div_mul_div_cancel]

end
end KT3.CI
#print axioms KT3.CI.pivot_section
