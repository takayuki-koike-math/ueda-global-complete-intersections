import DPStrictLift
import ANNS.ChapterIII.SubmanifoldMaps
import ANNS.ChapterIII.BlowupOver

/-! # §2.2. Identifying the strict transform with the original curve -/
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

variable {S : Set X}

theorem projection_iso (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0)
    (h : IsSubmanifold A S) :
    ∃ F : h.atlas.Biholo (smooth c e hw hS h).atlas,
      (∀ x, (F.e x).val = liftCurve c e x.val) ∧
      (∀ y, (F.e.symm y).val = c.proj y.val) := by
  have hm := lift_range c e hw hS h.closed
  let V := transform c S
  have hl (x : S) : liftCurve c e x.val ∈ V := by
    change liftCurve c e x.val ∈ transform c S
    rw [← hm]
    exact ⟨x,rfl⟩
  have hr (y : V) : ∃ x : S, liftCurve c e x.val = y.val := by
    change y.val ∈ Set.range (fun x : S => liftCurve c e x.val)
    rw [hm]
    exact y.property
  have hp (y : V) : c.proj y.val ∈ S := by
    obtain ⟨x,hx⟩ := hr y
    rw [← hx,proj_lift]
    exact x.property
  let L : S → V := fun x => ⟨liftCurve c e x.val,hl x⟩
  let R : V → S := fun y => ⟨c.proj y.val,hp y⟩
  have hL : Function.LeftInverse R L := fun x => Subtype.ext (proj_lift c e x.val)
  have hR : Function.RightInverse R L := by
    intro y
    obtain ⟨x,hx⟩ := hr y
    have he : L x = y := Subtype.ext hx
    rw [← he,hL x]
  let g := smooth c e hw hS h
  have h₁ : h.atlas.Regular g.atlas L :=
    (g.regular_iff L).mpr (lift_regular c e hw hS h)
  have h₂ : g.atlas.Regular h.atlas R :=
    (h.regular_iff R).mpr (c.regular.comp g.inclusion)
  exact ⟨⟨⟨L,R,hL,hR⟩,h₁,h₂⟩,fun _ => rfl,fun _ => rfl⟩

theorem map_transform (d : Center A p r) (S : Set X) :
    MapsTo (c.compare d).e (transform c S) (transform d S) := by
  change transform c S ⊆ (c.compare d).e ⁻¹' transform d S
  apply closure_minimal _ ((transform_closed d S).preimage (c.compare d).hol.continuous)
  intro y hy
  apply subset_closure
  change d.proj ((c.compare d).e y) ≠ p ∧ d.proj ((c.compare d).e y) ∈ S
  rw [c.compare_proj]
  exact hy

theorem compare_transform (d : Center A p r) (S : Set X) (y : c.space) :
    (c.compare d).e y ∈ transform d S ↔ y ∈ transform c S := by
  refine ⟨fun h => ?_,fun h => map_transform c d S h⟩
  have he := map_transform d c S h
  rwa [show (d.compare c).e ((c.compare d).e y) = y from
    (c.compare d).e.symm_apply_apply y] at he

theorem any_intersection (d : Center A p r) (hw : Adapted c e w)
    {D : Fin r → Set X} (hd : ∀ j, IsClosed (D j))
    (hD : ∀ x ∈ c.e.source, ∀ j, x ∈ D j ↔ w x j = 0) :
    (⋂ j, transform d (D j)) = transform d (⋂ j, D j) := by
  ext y
  rw [mem_iInter,← compare_transform d c (⋂ j, D j),← intersection c e hw hd hD,mem_iInter]
  exact forall_congr' fun j => (compare_transform d c (D j) y).symm

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.projection_iso
#print axioms KT3.CI.DP.Strict.map_transform
#print axioms KT3.CI.DP.Strict.compare_transform
#print axioms KT3.CI.DP.Strict.any_intersection
