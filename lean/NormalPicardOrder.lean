import ProductDisc
import NormalPicard

/-! # Reading the normal transition from the quadratic overlap condition -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open scoped Classical Topology
namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)

/-- On a punctured transverse line the quadratic error determines the first jet. -/
theorem ratio_of_order {j k : J} {p : Y} (hj : p ∈ O j) (hk : p ∈ O k) (t : ℂ)
    (ho : (fun x => t * P.w k x - P.w j x)
      =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] (fun x => P.w j x ^ 2)) :
    P.factor j k (i.val.base p) = t⁻¹ := by
  let L := P.factor j k ∘ P.ray j p
  have hc : ContinuousAt L 0 := by
    apply ContinuousAt.comp _ (P.ray_cont hj)
    rw [P.ray_zero hj]
    exact (Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _
      ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩).continuousAt
  have hd : (fun z => t * L z - 1) =O[𝓝[≠] (0 : ℂ)] (fun z => z) := by
    obtain ⟨C,hC⟩ := (ho.comp_tendsto (P.ray_order hj)).bound
    apply IsBigO.of_bound C
    filter_upwards [hC,self_mem_nhdsWithin,(P.ray_read hj).filter_mono nhdsWithin_le_nhds,
      (P.ray_ratio hj hk).filter_mono nhdsWithin_le_nhds] with z hz hn hr hq
    simp only [Function.comp_apply,hr.2,hq] at hz
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (show z ≠ 0 from hn))
    calc
      ‖t * L z - 1‖ * ‖z‖ = ‖t * (z * L z) - z‖ := by rw [← norm_mul]; congr 1; ring
      _ ≤ C * ‖z ^ 2‖ := hz
      _ = C * ‖z‖ * ‖z‖ := by rw [norm_pow,pow_two,mul_assoc]
  have hz := hd.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ht : ContinuousAt (fun z => t * L z - 1) 0 :=
    (continuousAt_const.mul hc).sub continuousAt_const
  have he := sub_eq_zero.mp (tendsto_nhds_unique
    (ht.tendsto.mono_left nhdsWithin_le_nhds) hz)
  rw [← P.ray_zero hj]
  exact eq_inv_of_mul_eq_one_right he

theorem normalized_of_order (N : Edges O Torus)
    (ho : ∀ j k p, p ∈ O j → p ∈ O k → (fun x => transition N j k p * P.w k x - P.w j x)
      =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] (fun x => P.w j x ^ 2)) :
    P.Normalized N :=
  fun j k p hj hk => P.ratio_of_order hj hk _ (ho j k p hj hk)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ratio_of_order
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.normalized_of_order
