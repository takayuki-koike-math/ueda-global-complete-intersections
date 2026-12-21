import ScalarPrimitiveDifferential
import ScalarPrimitiveChart

/-! # The descent equations follow from the ordinary mixed differential of a real potential -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Dolbeault
open ANNS.ChapterIII.UedaEstimate.Cech
open LocalDeRham
open scoped ContDiff Classical
open AnalyticGeometry.Picard (reals)
open ANNS.ChapterIII.Kazama.Potentials
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8100
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

namespace KT3.HodgeGauge
open KT3.DolbeaultPull
noncomputable section

variable {Y : TopCat.{0}}
    {A : Atlas Y} {q : ℕ} {b : A.Pure (q+1)}
    {J : Type} {O : J → Opens Y}

open KahlerOne ANNS.ManifoldExteriorDerivative
open Bidegree

variable [T2Space Y] [CompactSpace Y]
    (g : Fundamental.Metric b) (hg : g.Kahler) (η : Space g)
    (D : LaurentFamily.Potential O)

theorem descends_of_mixed
    (h : letI := b.charted
         ∀ j t y, y ∈ O j → y ∈ (b.coord t).source →
            ContDiffAt ℝ ∞ (D.p j ∘ (b.coord t).symm) (b.coord t y) ∧
            Step2Flat.dc (fun z => factor * (D.p j ((b.coord t).symm z) : ℂ)) (b.coord t y) =
              coordinate (b.coord t) (mixedSpace g η) (b.coord t y)) :
    Descends b D.edge (factor⁻¹ • antiCycle g hg (holomorphic g η)) := by
  let _ := b.charted
  let f (j : J) (y : Y) : ℂ := D.p j y
  have hs (j : J) (y : Y) (hy : y ∈ O j) :
      ContDiffAt ℝ ∞ (f j ∘ (b.coord y).symm) (b.coord y y) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (h j y y hy (b.mem y)).1
  have hf (j : J) := smooth_local_scalar b (f := f j) (U := O j) (hs j)
  let p (j : J) := asForm (hf j)
  let a := holomorphic g η
  have hp (j : J) : Represents (p j) (f j) := asForm_rep (hf j)
  refine descends_of_sections b D _ p hp ?_
  intro j
  change (line A).dbar _ 0 0 (p j) =
    (line A).restrictForm 0 1 le_top (factor⁻¹ • (antiCycle g hg a).val)
  rw [antiCycle_val]
  apply ext_center b
  intro y hy
  let c := (ScalarSection.display b y).val
  have hc : y ∈ c.base := b.mem y
  have hc' : y ∈ (DolbeaultPull.standard c).base := hc
  have he (w : ComplexTangent.H (q+1)) := (local_dbar_read (hp j) c hc hy w).trans
    (mixed_dbar a y (b.mem y) ((hs j y hy).differentiableAt (by simp))
      (h j y y hy (b.mem y)).2 w)
  change DolbeaultPull.read ((line A).dbar _ 0 0 (p j)) c y =
    DolbeaultPull.read ((line A).restrictForm 0 1 le_top (factor⁻¹ • antiForm b a)) c y
  unfold DolbeaultPull.read
  rw [Presentation.Form.point_restrict _ (DolbeaultPull.standard c) le_top hc' hy,
    Presentation.Form.point_smul]
  have ht := Presentation.Form.point_degree ((line A).dbar _ 0 0 (p j))
    (DolbeaultPull.standard c) hc' hy 0
  have hu := Presentation.Form.point_degree (antiForm b a) (DolbeaultPull.standard c) hc' (by trivial) 0
  refine (anti_recover ht).symm.trans ?_
  rw [← anti_recover hu,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]
  exact congrArg (fun z : ℂ => z • basisGen .anti l) (he (Pi.single l 1))

end
end KT3.HodgeGauge

#print axioms KT3.HodgeGauge.descends_of_mixed
