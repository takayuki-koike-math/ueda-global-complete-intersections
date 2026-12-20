import SerreAdjunction
import ResidueComparison
import SerreIntegral
import ResidueSegment
import KahlerRestriction

/-! # The Serre transpose of restriction on H¹ and its action on representatives. -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.NonnegativeCohomology
open KT3.StructureDual
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8400

namespace KT3.SerreRestriction
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {AX : Atlas X} {AY : Atlas Y} {q l : ℕ}
  {bx : AX.Pure (l+1)} {by' : AY.Pure (q+1)}
  (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
  (r : H1 AX →ₗ[ℂ] H1 AY)

abbrev K {Z : Type} [TopologicalSpace Z] {B : Atlas Z} {m : ℕ} (b : B.Pure (m+1)) :=
  Serre.Group B (canonical b) m

abbrev dualCycle {Z : Type} [TopologicalSpace Z] {B : Atlas Z} {m : ℕ} (_ : B.Pure (m+1)) :=
  CanonicalDual.Cocycles (line B) (m+1) m

def lift : Serre.Group AX (trivial AX) 1 →ₗ[ℂ] Serre.Group AY (trivial AY) 1 :=
  (compare AY).symm.toLinearMap.comp (r.comp (compare AX).toLinearMap)

def transpose : K by' →ₗ[ℂ] K bx :=
  Serre.Adjoint.transpose (iso AX) gx (Nat.add_comm 1 l)
    (iso AY) gy (Nat.add_comm 1 q) (lift r)

theorem transpose_apply (y : K by') (x : H1 AX) :
    pairing gx (Nat.add_comm 1 l) (transpose gx gy r y) x =
      pairing gy (Nat.add_comm 1 q) y (r x) := by
  have he : lift r ((compare AX).symm x) = (compare AY).symm (r x) := by
    simp only [lift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact (Serre.Adjoint.transpose_apply (iso AX) gx (Nat.add_comm 1 l)
    (iso AY) gy (Nat.add_comm 1 q) (lift r) y ((compare AX).symm x)).trans
    (congrArg (fun a => Serre.induced (iso AY) gy (Nat.add_comm 1 q) a y) he)

theorem onto (hr : Function.Injective r) : Function.Surjective (transpose gx gy r) :=
  Serre.Adjoint.transpose_surjective (iso AX) gx (Nat.add_comm 1 l) (iso AY) gy
    (Nat.add_comm 1 q) (u := lift r)
    ((compare AY).symm.injective.comp (hr.comp (compare AX).injective))

theorem transpose_zero (y : K by') :
    transpose gx gy r y = 0 ↔ ∀ x, pairing gy (Nat.add_comm 1 q) y (r x) = 0 := by
  simp_rw [← transpose_apply gx gy r]
  constructor
  · intro t x
    rw [t, map_zero]
    rfl
  · exact fun h => (nondeg gx (Nat.add_comm 1 l)).1 _ h

theorem dol_eq (u : Anti AX) (b : AX.Pure (l+1)) :
    antiClass b u = AnalyticGeometry.Picard.Torus.dol b
      (classOf _ (fun _ z => (line AX).data.dbar_square z) 1 u) := by
  rfl

theorem transpose_iff_integral (w : dualCycle bx) (θ : dualCycle by') :
    CanonicalDual.project (iso AX) bx l w =
      transpose gx gy r (CanonicalDual.project (iso AY) by' q θ) ↔
    ∀ u v, antiClass by' v = r (antiClass bx u) →
      Serre.integral (E := line AX) gx u.val w.val =
      Serre.integral (E := line AY) gy v.val θ.val := by
  constructor
  · intro he u v hv
    rw [integral_pairing, integral_pairing, hv, he, transpose_apply]
  · intro h
    apply sub_eq_zero.mp
    apply (nondeg gx (Nat.add_comm 1 l)).1
    intro x
    obtain ⟨u, rfl⟩ := anti_surjective bx x
    obtain ⟨v, hv⟩ := anti_surjective by' (r (antiClass bx u))
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, transpose_apply, ← hv,
      ← integral_pairing, ← integral_pairing]
    exact h u v hv

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.transpose_apply
#print axioms KT3.SerreRestriction.onto
#print axioms KT3.SerreRestriction.transpose_zero
#print axioms KT3.SerreRestriction.dol_eq
#print axioms KT3.SerreRestriction.transpose_iff_integral
