import CLPTExact

/-! # Recovering first cohomology vanishing from exactness of the twisted dual complex

The comparison only uses the three consecutive bidegrees in the exactness test.
All maps are on forms; neither cohomology vanishing nor an identification on
cohomology is part of the comparison data.
-/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Serre ANNS.NonnegativeCohomology
open KT3.CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.CI.CLPT
noncomputable section
variable {X : Type} [TopologicalSpace X] {AX : Atlas X}
    {E L : HolBundle.Object AX 1} {M : Serre.Coefficients AX}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {α : AntiParameter L V} {q : ℕ} {a : V}

abbrev TopForm (E : HolBundle.Object AX 1) (q k : ℕ) :=
  (dualPresentation E).Form ⊤ (q+1+1) k

/-- The two squares intertwine the Dolbeault differential of the new dual
bundle with the perturbed differential on the original dual bundle. -/
def Transport (E : HolBundle.Object AX 1) (α : AntiParameter L V) (q : ℕ) (a : V) : Prop :=
  ∃ (prev : TopForm E q q ≃ TopForm L q q)
    (mid : TopForm E q (q+1) ≃ TopForm L q (q+1))
    (next : TopForm E q (q+2) ≃ TopForm L q (q+2)),
    next 0 = 0 ∧
    (∀ u, mid ((dualPresentation E).dbar ⊤ (q+1+1) q u) =
      (dualPresentation L).dbar ⊤ (q+1+1) q (prev u) - α.wedge (q+1+1) q a (prev u)) ∧
    ∀ u, next ((dualPresentation E).dbar ⊤ (q+1+1) (q+1) u) =
      (dualPresentation L).dbar ⊤ (q+1+1) (q+1) (mid u) - α.wedge (q+1+1) (q+1) a (mid u)

theorem Transport.of_linear
    (prev : TopForm E q q ≃ₗ[ℂ] TopForm L q q)
    (mid : TopForm E q (q+1) ≃ₗ[ℂ] TopForm L q (q+1))
    (next : TopForm E q (q+2) ≃ₗ[ℂ] TopForm L q (q+2))
    (h₁ : ∀ u, mid ((dualPresentation E).dbar ⊤ (q+1+1) q u) =
      (dualPresentation L).dbar ⊤ (q+1+1) q (prev u) - α.wedge (q+1+1) q a (prev u))
    (h₂ : ∀ u, next ((dualPresentation E).dbar ⊤ (q+1+1) (q+1) u) =
      (dualPresentation L).dbar ⊤ (q+1+1) (q+1) (mid u) - α.wedge (q+1+1) (q+1) a (mid u)) :
    Transport E α q a :=
  ⟨prev.toEquiv,mid.toEquiv,next.toEquiv,map_zero next,h₁,h₂⟩

theorem Transport.primitive (ht : Transport E α q a) (hs : α.ExactAt q a)
    (u : TopForm E q (q+1)) (hu : (dualPresentation E).dbar ⊤ (q+1+1) (q+1) u = 0) :
    ∃ v : TopForm E q q, (dualPresentation E).dbar ⊤ (q+1+1) q v = u := by
  obtain ⟨p,m,n,z,h₁,h₂⟩ := ht
  have h := h₂ u
  rw [hu,z] at h
  obtain ⟨w,hw⟩ := hs (m u) (sub_eq_zero.mp h.symm)
  refine ⟨p.symm w,m.injective ?_⟩
  rw [h₁,Equiv.apply_symm_apply]
  exact hw

variable [T2Space X] [CompactSpace X]

theorem Transport.dual_zero (e : M ≅ E.sheaf) (bx : AX.Pure (q+1+1))
    (ht : Transport E α q a) (hs : α.ExactAt q a) :
    Subsingleton (Serre.Group AX (Serre.twist bx M) (q+1)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨w,rfl⟩ := CanonicalDual.onto e bx (q+1) x
  obtain ⟨v,hv⟩ := ht.primitive hs w.val w.property
  let δ := (dualPresentation E).dbar ⊤ (q+1+1)
  have hd : ∀ n y, δ (n+1) (δ n y) = 0 := fun _ y => (dualPresentation E).dbar_square y
  have hk : classOf δ hd (q+1) w = 0 := by
    change (boundaries δ hd (q+1)).mkQ w = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨v,Subtype.ext hv⟩
  change twisted bx e (q+1) (classOf δ hd (q+1) w) = 0
  rw [hk,map_zero]

theorem vanish_of_transport {bx : AX.Pure (q+1+1)} (e : M ≅ E.sheaf)
    (gx : Fundamental.Metric bx) (ht : Transport E α q a) (hs : α.ExactAt q a) :
    Subsingleton (Serre.Group AX M 1) := by
  have hz := ht.dual_zero e bx hs
  apply subsingleton_of_forall_eq 0
  intro u
  apply (Serre.induced e gx (Nat.add_comm 1 (q+1))).injective
  rw [map_zero]
  ext x
  rw [hz.elim x 0,map_zero]
  rfl

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.Transport.of_linear
#print axioms KT3.CI.CLPT.Transport.primitive
#print axioms KT3.CI.CLPT.Transport.dual_zero
#print axioms KT3.CI.CLPT.vanish_of_transport
