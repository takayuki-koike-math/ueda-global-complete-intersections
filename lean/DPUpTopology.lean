import ANNS.ChapterIII.BlowupProper
import ANNS.ChapterIII.ProjectiveConnected

/-! # §2.1. Connectedness and second countability of the point blow-up

Blowdown is a closed surjection. Its only non-singleton fiber is the
image of a connected complex projective space. -/

open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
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

variable {X : Type} [TopologicalSpace X] [T1Space X] {A : Atlas X} {p : X} {n : ℕ}
    (c : Center A p n)

theorem up_countable [SecondCountableTopology X] :
    SecondCountableTopology c.space := c.countable

theorem fiber_preconnected (x : X) : IsPreconnected (c.proj ⁻¹' {x}) := by
  by_cases h : x = p
  · rw [h,c.over_center]
    let : ConnectedSpace (Direction n) := ProjectiveAtlas.standard_connected n
    exact isPreconnected_range c.hol_exceptional.continuous
  have he : c.proj ⁻¹' {x} = {c.outer.symm x} := by
    ext z
    change c.proj z = x ↔ z = c.outer.symm x
    refine ⟨fun he => ?_,fun he => he.symm ▸ c.proj_outer x⟩
    subst x
    exact (c.outer.left_inv (c.in_outer.mpr h)).symm
  rw [he]
  exact isPreconnected_singleton

theorem up_connected [ConnectedSpace X] : ConnectedSpace c.space := by
  have hc : IsPreconnected (Set.univ : Set c.space) := by
    apply isPreconnected_closed_iff.mpr
    rintro U V hU hV h ⟨u,_,hu⟩ ⟨v,_,hv⟩
    have hc : (Set.univ : Set X) ⊆ c.proj '' U ∪ c.proj '' V := by
      intro x _
      obtain ⟨y,rfl⟩ := c.onto x
      rcases h (Set.mem_univ y) with hy|hy
      · exact Or.inl ⟨y,hy,rfl⟩
      exact Or.inr ⟨y,hy,rfl⟩
    obtain ⟨x,_,⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩ :=
      isPreconnected_closed_iff.mp (isPreconnected_univ (α := X)) _ _
        (c.closed U hU) (c.closed V hV) hc ⟨_,trivial,u,hu,rfl⟩ ⟨_,trivial,v,hv,rfl⟩
    obtain ⟨w,_,hw⟩ := isPreconnected_closed_iff.mp (fiber_preconnected c x)
      U V hU hV ((Set.subset_univ _).trans h) ⟨y,ey,hy⟩ ⟨z,ez,hz⟩
    exact ⟨w,trivial,hw⟩
  let : PreconnectedSpace c.space := ⟨hc⟩
  exact ⟨⟨c.outer.symm p⟩⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.up_countable
#print axioms KT3.CI.DP.Strict.fiber_preconnected
#print axioms KT3.CI.DP.Strict.up_connected
