import ResidueComparison
import SerreIntegral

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


/-- For every pair of representatives of the two classes the ANNS integral
equals one. The coordinate residue convention still needs a trace comparison. -/
theorem lemma44 {B H : Type} [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {V : Submodule ℂ H}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (r : HodgeRestriction B H (H1 AX) (H1 AY) V)
    (hs : (ShortComplex.mk ι p z).ShortExact)
    (e : Group AX L q ≃ₗ[ℂ] Group AY (canonical by') q)
    (trace : ∀ y x, pairing gx (Nat.add_comm 1 (q+1)) (boundary hs q (e.symm y)) x =
      pairing gy (Nat.add_comm 1 q) y (r.classes x))
    {v : H} (hv : v ∈ Vᗮ) (hu : ‖v‖ = 1) :
    ∃ ξ : Group AX N q, (∃ u, antiClass by' u = r.hodgeY v) ∧
      (∃ θ, CanonicalDual.project (iso AY) by' q θ = e (induced p q ξ)) ∧
      ∀ u θ, antiClass by' u = r.hodgeY v →
        CanonicalDual.project (iso AY) by' q θ = e (induced p q ξ) →
        Serre.integral (E := line AY) gy u.val θ.val = 1 := by
  obtain ⟨ξ,hξ⟩ := r.residue_pairing (ofSequence gx gy r.classes hs e trace) hv hu
  exact ⟨ξ,normalized gy hξ⟩

end
end KT3.ResidueCohomology
#print axioms KT3.ResidueCohomology.lemma44
