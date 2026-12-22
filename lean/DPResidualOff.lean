import DPResidualLimit
import DPResidualInput

/-! # Local defining tuples for strict transforms at and away from the center -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

open HolBundle
variable {X Y : TopCat.{0}} [T1Space X] {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {F : HolBundle.Object AX 1}
    {s : Fin m → Descent.Frame.sec F.sheaf ⊤} (c : Center AX (i.val.base q) r)
    {z : c.space}

open Blow
abbrev baseLocus (i : A.object ⟶ AX.object) : Set X :=
  Set.range (show Y → X from i.val.base)

def ResultAt (g : c.space → H m) (z : c.space) : Prop :=
  (z ∈ transform c (baseLocus i) ↔ g z = 0) ∧
  (g z = 0 → ∀ (l : ℕ) (a : OpenPartialHomeomorph c.space (H l)),
    c.atlas.Admits ⟨l,a⟩ → z ∈ a.source →
    Function.Surjective (fderiv ℂ (g ∘ a.symm) (a z)))

def DividesAt (s : Fin m → Descent.Frame.sec F.sheaf ⊤) (z : c.space) : Prop :=
  ∃ U : Opens X, ∃ a : Descent.Frame F.sheaf U, ∃ j : Radial.Idx r,
    c.proj z ∈ U ∧ z ∈ Radial.U c j ∧ ∃ g : c.space → H m, c.atlas.Good g z ∧
    (∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • g y) ∧
    ResultAt c g z

omit [T1Space X] in
theorem base_iff (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) {U : Opens X} (a : Descent.Frame F.sheaf U)
    {x : X} (hx : x ∈ U) : x ∈ baseLocus i ↔ components s a x = 0 := by
  refine ⟨?_,hz x U a hx⟩
  rintro ⟨y,rfl⟩
  exact (tr.at_frame y a hx).1

theorem outside_division (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (hc : IsClosed (baseLocus i)) (hp : c.proj z ≠ i.val.base q) :
    DividesAt c s z := by
  obtain ⟨U,hu,⟨a⟩⟩ := slice_frame F.rank (c.proj z)
  refine ⟨U,a,none,hu,hp,components s a ∘ c.proj,
    (components_good s a hu).comp (c.regular z),Eventually.of_forall (fun _ => (one_smul ℂ _).symm),
    (off_iff c hc hp).trans (base_iff bx tr hz a hu),?_⟩
  intro h0 l d hd hd'
  obtain ⟨y,hy⟩ := (base_iff bx tr hz a hu).mpr h0
  change i.val.base y = c.proj z at hy
  have hs : Function.Surjective (fderiv ℂ (components s a ∘ (bx.coord (c.proj z)).symm)
      (bx.coord (c.proj z) (c.proj z))) := by
    rw [← hy]
    exact (tr.at_frame y a (hy.symm ▸ hu)).2
  have he : c.outer.symm (c.proj z) = z := c.outer.left_inv (c.in_outer.mpr hp)
  have ht := onto_via (components s a) (bx.coord _) (bx.admitted _) (bx.mem _)
    (components_good s a hu) hs c.proj c.outer.symm (c.regular _) (c.lift_outside hp)
    c.proj_outer d hd (by rwa [he])
  rwa [he] at ht

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.base_iff
#print axioms KT3.CI.DP.Strict.outside_division
