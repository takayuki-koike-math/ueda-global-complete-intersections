import DPModification
import ANNS.ChapterIII.BlowupDense
import ANNS.ChapterIII.BlowupProper

/-! # The ANNS point blow-up supplies the modification and the exceptional fibre -/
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

variable {V : TopCat.{0}} [CompactSpace V] [T2Space V] {B : Atlas V} {o : V}
    {k : ℕ} (c : PointBlowup.Center B o k) (b : B.Pure (k+1))

theorem point_compact : CompactSpace c.space := by
  constructor
  simpa only [Set.preimage_univ] using c.proper.isCompact_preimage isCompact_univ

omit [CompactSpace V] in
theorem point_dense : Dense (c.outer.symm '' {z | z ≠ o}) := by
  apply c.dense.mono
  intro z hz
  exact ⟨c.proj z,hz,c.outer.left_inv (c.in_outer.mpr hz)⟩

def point_modification (L : HolBundle.Object c.atlas 1)
    (h : (Line.dual (Tangent.canonical b)).data.Metric) (hp : h.IsPositive)
    (g : Fundamental.Metric b) (hg : g.Kahler)
    (g' : Fundamental.Metric (c.pure b)) (hg' : g'.Kahler) :
    Modification ⟨TopCat.of c.space,c.atlas,L⟩ (k+1) :=
  ⟨V,inferInstance,inferInstance,B,b,h,hp,g,hg,
    point_compact c,c.separated,c.pure b,g',hg',c.proj,c.regular,o,c.outer.symm,
    fun _ hz => c.lift_outside hz,c.proj_outer,point_dense c⟩

end
end KT3.CI.DP
#print axioms KT3.CI.DP.point_compact
#print axioms KT3.CI.DP.point_dense
#print axioms KT3.CI.DP.point_modification
