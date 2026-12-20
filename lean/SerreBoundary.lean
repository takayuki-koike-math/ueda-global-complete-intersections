import SerreTube
import SerreExact
import EmbeddingPolar

/-! # The Serre transpose and the connecting map in the residue sequence -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.NonnegativeCohomology
open KT3.StructureDual
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8400


open Filter MeasureTheory
open scoped Topology
namespace KT3.SerreRestriction
noncomputable section
open SerreTube IdealSequence ResidueCohomology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [PreconnectedSpace X] [SecondCountableTopology X] [SecondCountableTopology Y]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {AX : Atlas X} {A : Atlas Y} {q : ℕ}
  {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
  {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
  (r : H1 AX →ₗ[ℂ] H1 A) (δ : K by' →ₗ[ℂ] K bx)

/-- On X, w represents the connecting class. On Y, θ represents the
original class. One primitive on the exterior for each radius is enough.
The normal coefficient at radius zero is a pointwise condition. -/
def Collar (i : A.object ⟶ AX.object) (u : Anti AX) (v : Anti A)
    (w : dualCycle bx) (θ : dualCycle by') : Prop :=
  ∃ ρ : X → ℝ, Continuous ρ ∧ (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧
    ∃ P : Normal.Patch Y (q+1),
      P.theta = Serre.Excision.density (E := line A) gy v.val θ.val ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (Comparison (outside ρ t) (2*(q+1))
        (Serre.Excision.away (E := line AX) gx u.val w.val (outside ρ t)) (radial gy P t))

include hi in
theorem integral_of_collar {u : Anti AX} {v : Anti A} {w : dualCycle bx} {θ : dualCycle by'}
    (h : Collar gx gy i u v w θ) :
    Serre.integral (E := line AX) gx u.val w.val =
      factor * Serre.integral (E := line A) gy v.val θ.val := by
  obtain ⟨ρ,hρ,hp,P,hP,hc⟩ := h
  have hr : SerreTube.Positive gx ρ := by
    let _ := borel X
    exact (image_ae_outside hi by' gx).mono hp
  exact SerreTube.integral (E := line AX) gx u.val w.val (L := line A)
    gy v.val θ.val ρ hρ hr P hP hc

/-- The data are only requested on a set of representatives surjecting
onto H¹. For a Kähler pair one uses the conjugates of holomorphic forms. -/
def Lifts {I : Type} (i : A.object ⟶ AX.object)
    (u : I → Anti AX) (v : I → Anti A) : Prop :=
  ∀ θ : dualCycle by', ∃ w : dualCycle bx,
    CanonicalDual.project (iso AX) bx (q+1) w =
      δ (CanonicalDual.project (iso A) by' q θ) ∧
    ∀ a, Collar gx gy i (u a) (v a) w θ

include hi in
theorem boundary_pairing {I : Type} {u : I → Anti AX} {v : I → Anti A}
    (hu : Function.Surjective (fun a => antiClass bx (u a)))
    (hv : ∀ a, r (antiClass bx (u a)) = antiClass by' (v a))
    (h : Lifts gx gy δ i u v) (y : K by') (x : H1 AX) :
    pairing gx (Nat.add_comm 1 (q+1)) (δ y) x =
      factor * pairing gy (Nat.add_comm 1 q) y (r x) := by
  obtain ⟨a,rfl⟩ := hu x
  obtain ⟨θ,rfl⟩ := CanonicalDual.onto (iso A) by' q y
  obtain ⟨w,hw,hc⟩ := h θ
  rw [← hw, hv, ← integral_pairing, ← integral_pairing]
  exact integral_of_collar hi gx gy (hc a)

include hi in
theorem boundary_transpose {I : Type} {u : I → Anti AX} {v : I → Anti A}
    (hu : Function.Surjective (fun a => antiClass bx (u a)))
    (hv : ∀ a, r (antiClass bx (u a)) = antiClass by' (v a))
    (h : Lifts gx gy δ i u v) (y : K by') :
    δ y = factor • transpose gx gy r y := by
  apply sub_eq_zero.mp
  apply (nondeg gx (Nat.add_comm 1 (q+1))).1
  intro x
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul, LinearMap.smul_apply,
    smul_eq_mul, transpose_apply, boundary_pairing hi gx gy r δ hu hv h]

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.integral_of_collar
#print axioms KT3.SerreRestriction.boundary_pairing
#print axioms KT3.SerreRestriction.boundary_transpose
