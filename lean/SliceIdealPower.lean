import ANNS.ChapterIII.SpaceVanishingIdeal

/-! # Pulling powers of vanishing ideals along a map of pairs -/
open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry QuotientCoherence AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace KT3.VanishingPull
noncomputable section
variable {T R : LocRingSpC} (b : T ⟶ R)
    {C : Set T.space} {D : Set R.space}

theorem map_le (h : Set.MapsTo b.val.base C D) (z : T.space) :
    Ideal.map (b.val.stalkMap z).hom ((vanishing R D).atPoint (b.val.base z)) ≤
      (vanishing T C).atPoint z := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro u hu
  obtain ⟨U,hz,s,rfl⟩ := R.space.presheaf.exists_germ_eq u
  let V := (Opens.map b.val.base).obj U
  change b.val.toHom.stalkMap z (R.space.presheaf.germ U _ hz s) ∈ (vanishing T C).atPoint z
  rw [PresheafedSpace.stalkMap_germ_apply b.val.toHom U z hz s]
  apply (vanishing_germ (R := T) (U := V) hz (b.val.c.app (op U) s)).mpr
  have he := (vanishing_germ (R := R) (A := D) hz s).mp hu
  filter_upwards [b.val.base.hom.continuous.continuousAt.eventually he] with y hy hyV hyC
  exact (LocRingSpC.remark_3_95 b (V := U) ⟨y,hyV⟩ s).trans (hy hyV (h hyC))

theorem map_pow_le (h : Set.MapsTo b.val.base C D) (z : T.space) (m : ℕ) :
    Ideal.map (b.val.stalkMap z).hom ((vanishing R D).atPoint (b.val.base z) ^ m) ≤
      (vanishing T C).atPoint z ^ m := by
  rw [Ideal.map_pow]
  have he := map_le b h z
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    exact Ideal.mul_mem_mul (ih hx) (he hy)

end
end KT3.VanishingPull
#print axioms KT3.VanishingPull.map_le
#print axioms KT3.VanishingPull.map_pow_le
