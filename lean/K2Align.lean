import K2AlignShift
import K2AlignParallel

/-! # Comparing arbitrary finite systems by successive parallel coordinate changes -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {B : Coordinates N ι} {u v a b : System J ι Y}
    {V : Opens Y} {x y : PatchMap ι Y}



variable [CompactSpace Y] [ConnectedSpace Y] [Nonempty ι] {t : ℕ}

theorem align_coeff (cov : iSup U = ⊤) (hm : m ≤ t)
    (hu : OfType A B m u) (hv : OfType A B t v) :
    ∃ w, OfType A B t w ∧ ∀ j p, p ∈ U j → ∀ e, e < m →
      coeffAt (w j) p e = coeffAt (u j) p e := by
  induction m with
  | zero => exact ⟨v,hv,fun _ _ _ _ he => False.elim (Nat.not_lt_zero _ he)⟩
  | succ d ih =>
    obtain ⟨w,hw,he⟩ := ih (Nat.le_of_succ_le hm) (hu.lower (Nat.le_succ d))
    have hp := parallel_difference cov hu (hw.lower hm)
      (fun j p hj e hl => (he j p hj e hl).symm)
    refine ⟨_,hw.shift_by hp,?_⟩
    intro j p hj e hl
    obtain ⟨below,atDegree⟩ := shift_coeff hw hp hj
    rcases Nat.lt_succ_iff.mp hl |>.eq_or_lt with rfl | h
    · rw [atDegree]
      abel
    exact (below e h).trans (he j p hj e h)

/-- Truncate a higher-order witness to a given lower-order one by target
coordinate changes without selecting a priori compatible jets. -/
theorem align_type (cov : iSup U = ⊤) (hm : m ≤ t)
    (hu : OfType A B m u) (hv : OfType A B t v) :
    ∃ w, OfType A B t w ∧ ∀ j p, p ∈ U j → Near (w j) (u j) p m := by
  obtain ⟨w,hw,he⟩ := align_coeff cov hm hu hv
  refine ⟨w,hw,fun j p hp => close_near (hw.tangent j) (hu.tangent j) ?_ hp⟩
  exact fun y hy => coeff_close (hw.tangent j) (hu.tangent j) hy (he j y hy)

end
end KT3.VectorJet
#print axioms KT3.VectorJet.align_coeff
#print axioms KT3.VectorJet.align_type
