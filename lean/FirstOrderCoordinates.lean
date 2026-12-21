import NormalPicardOrder
import NormalPicardUnit

/-! # The first-order coordinate identity of the local setup -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n) (cov : iSup U = ⊤)
    (L : HolBundle.Object A 1)

/-- At each point the transition has a constant phase on a neighborhood.
We need only continuity of the correction at the point. -/
def FirstOrder : Prop :=
  ∀ j k p, p ∈ U j → p ∈ U k → ∃ (t : ℂ) (a : X → ℂ),
    ‖t‖ = 1 ∧ ContinuousAt a (i.val.base p) ∧ a (i.val.base p) = 0 ∧
    ∀ᶠ x in 𝓝 (show X from i.val.base p), t * P.w k x = (1 + a x) * P.w j x

theorem unit_of_firstOrder (h : P.FirstOrder) : P.UnitFrames := by
  intro j k p hj hk
  obtain ⟨t,a,ht,ha,hz,he⟩ := h j k p hj hk
  have hc : ContinuousAt (P.factor j k) (i.val.base p) :=
    (Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _
      ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩).continuousAt
  have eq : (fun z => t * P.factor j k (P.ray j p z)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => 1 + a (P.ray j p z)) := by
    filter_upwards [((P.ray_tendsto hj).eventually he).filter_mono nhdsWithin_le_nhds,
      (P.ray_read hj).filter_mono nhdsWithin_le_nhds,
      (P.ray_ratio hj hk).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z e r g hn
    apply mul_right_cancel₀ (show z ≠ 0 from hn)
    rw [g,r.2,mul_comm z,← mul_assoc] at e
    exact e
  have htend := (P.ray_tendsto hj).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have hh : t * P.factor j k (i.val.base p) = 1 + a (i.val.base p) :=
    tendsto_nhds_unique ((tendsto_const_nhds.mul (hc.tendsto.comp htend)).congr' eq)
      (tendsto_const_nhds.add (ha.tendsto.comp htend))
  simpa only [norm_mul,ht,one_mul,hz,add_zero,norm_one] using congrArg norm hh

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.unit_of_firstOrder
