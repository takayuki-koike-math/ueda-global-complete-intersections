import DPDescent
import DPHodge
import DPFlagKodaira

/-! # Vanishing on a modification of a Fano manifold at a point -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent HolBundle HolBundle.Presentation
open AnalyticGeometry.Adjunction
open KT3.KahlerOne
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open HolBundle.Presentation.Hodge

/-- Only the inverse away from the centre is needed. The chosen value
at the centre is any point in the exceptional fibre. -/
structure Modification (S : Stage) (k : ℕ) where
  V : TopCat.{0}
  compact : CompactSpace V
  t2 : T2Space V
  B : Atlas V
  dim : B.Pure k
  h : (Line.dual (Tangent.canonical dim)).data.Metric
  positive : h.IsPositive
  baseMetric : Fundamental.Metric dim
  baseK : baseMetric.Kahler
  upComp : CompactSpace S.X
  upT2 : T2Space S.X
  up : S.A.Pure k
  upperMetric : Fundamental.Metric up
  upperK : upperMetric.Kahler
  π : S.X → V
  proj : S.A.Regular B π
  o : V
  backMap : V → S.X
  good : ∀ z, z ≠ o → B.RegularAt S.A backMap z
  inv : ∀ z, π (backMap z) = z
  dense : Dense (backMap '' {z | z ≠ o})

variable {S : Stage} {k : ℕ} (D : Modification S k) (hn : 2 ≤ k)
include D hn

theorem Modification.vanish : Subsingleton (S.H1 0) := by
  let := D.compact
  let := D.t2
  let := D.upComp
  let := D.upT2
  have hv := anticanonical_vanish D.dim D.h D.positive
  exact (trivial_zero_iff D.upperMetric D.upperK).mpr
    (no_new_forms D.up D.backMap D.dim D.π hn D.o D.proj D.good D.inv D.dense
      ((trivial_zero_iff D.baseMetric D.baseK).mp hv))

/-- In the Fano case both groups vanish, so the linear identification
used by the flag induction is unique. -/
def Modification.input (D : Modification S k) (hn : 2 ≤ k) : BlowupInput S k := by
  let := D.compact
  let := D.t2
  have hv := anticanonical_vanish D.dim D.h D.positive
  exact ⟨D.V,D.compact,D.t2,D.B,D.dim,D.h,D.positive,LinearEquiv.ofBijective
    (0 : Serre.Group D.B (Line.trivial D.B).sheaf 1 →ₗ[ℂ]
      Serre.Group S.A (Line.trivial S.A).sheaf 1)
    ⟨fun _ _ _ => hv.elim _ _,fun _ => ⟨0,(D.vanish hn).elim _ _⟩⟩⟩

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Modification.vanish
#print axioms KT3.CI.DP.Modification.input
