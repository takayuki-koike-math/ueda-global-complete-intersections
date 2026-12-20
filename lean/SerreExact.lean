import SerreFactor
import SerreRestriction
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.NonnegativeCohomology
open KT3.StructureDual
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8400

namespace KT3.SerreRestriction
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {AX : Atlas X} {AY : Atlas Y} {q : ℕ}
  {bx : AX.Pure (q+1+1)} {by' : AY.Pure (q+1)}
  (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
  (r : H1 AX →ₗ[ℂ] H1 AY)


open ResidueCohomology
variable {L N : Serre.Coefficients AX} {ι : canonical bx ⟶ N}
  {p : N ⟶ L} {z : ι ≫ p = 0} (hs : (ShortComplex.mk ι p z).ShortExact)
  (e : Serre.Group AX L q ≃ₗ[ℂ] K by')

/-- The comparison needed to get exactness, before fixing the scalar in
the boundary. It is enough to test closed polar forms. -/
def Orthogonal : Prop :=
  ∀ ξ x, pairing gy (Nat.add_comm 1 q) (e (induced p q ξ)) (r x) = 0

include hs in
theorem exact_transpose (hN : Subsingleton (Serre.Group AX N (q+1))) (hr : Function.Injective r)
    (h : Orthogonal (p := p) gy r e) :
    Function.Exact (e.toLinearMap.comp (induced p q)) (transpose gx gy r) := by
  have := (Serre.finite_pair bx (iso AX) 1 (q+1)).2
  apply Serre.Adjoint.exact_of_onto (transported hs e)
    ((onto_boundary hs q hN).comp e.symm.surjective) (onto gx gy r hr)
  intro ξ
  exact (transpose_zero gx gy r _).mpr (h ξ)

/-- This package uses the transpose, not an implicitly normalized Ext
boundary. Its residue and both of its pairings are unchanged. -/
def duality
    (he : Function.Exact (e.toLinearMap.comp (induced p q)) (transpose gx gy r)) :
    ResidueDuality (H1 AX) (H1 AY) (Serre.Group AX N q) (K by') (K bx) r where
  residue := e.toLinearMap.comp (induced p q)
  boundary := transpose gx gy r
  exactness := he
  serreX := pairing gx (Nat.add_comm 1 (q+1))
  serreY := pairing gy (Nat.add_comm 1 q)
  nondegX := nondeg gx _
  nondegY := nondeg gy _
  naturality := transpose_apply gx gy r

include hs in
theorem exact_of_scaled {c : ℂ} (hc : c ≠ 0)
    (h : ∀ y, boundary hs q (e.symm y) = c • transpose gx gy r y) :
    Function.Exact (e.toLinearMap.comp (induced p q)) (transpose gx gy r) := by
  intro y
  have ht := transported hs e y
  change boundary hs q (e.symm y) = 0 ↔ _ at ht
  rw [h, smul_eq_zero, or_iff_right hc] at ht
  exact ht

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.exact_transpose
#print axioms KT3.SerreRestriction.duality
#print axioms KT3.SerreRestriction.exact_of_scaled
