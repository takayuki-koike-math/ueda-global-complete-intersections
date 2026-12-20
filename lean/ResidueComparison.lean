import ResidueCohomology
import StructureDual

/-! # The residue sequence and the two actual Serre pairings. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison

attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterIII.ComplexGeometry
open Serre
namespace KT3.ResidueCohomology
open StructureDual
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {AY : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : AY.Pure (q+1)}
    {N L : Coefficients AX}
    {ι : canonical bx ⟶ N} {p : N ⟶ L} {z : ι ≫ p = 0}

/-- The remaining comparison is the trace identity for the connecting map.
Its sign must use the same choice of residue and orientation as the integral. -/
def ofSequence
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (r : H1 AX →ₗ[ℂ] H1 AY)
    (hs : (ShortComplex.mk ι p z).ShortExact)
    (e : Group AX L q ≃ₗ[ℂ] Group AY (canonical by') q)
    (trace : ∀ y x, pairing gx (Nat.add_comm 1 (q+1)) (boundary hs q (e.symm y)) x =
      pairing gy (Nat.add_comm 1 q) y (r x)) :
    ResidueDuality (H1 AX) (H1 AY) (Group AX N q)
      (Group AY (canonical by') q) (Group AX (canonical bx) (q+1)) r where
  residue := e.toLinearMap.comp (induced p q)
  boundary := (boundary hs q).comp e.symm.toLinearMap
  exactness := transported hs e
  serreX := pairing gx (Nat.add_comm 1 (q+1))
  serreY := pairing gy (Nat.add_comm 1 q)
  nondegX := nondeg gx _
  nondegY := nondeg gy _
  naturality := trace

end
end KT3.ResidueCohomology
#print axioms KT3.ResidueCohomology.ofSequence
