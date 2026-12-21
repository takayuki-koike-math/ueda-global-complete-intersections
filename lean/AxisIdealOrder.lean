import AxisIdealOrderCorrection

/-! # The quadratic transition law and uniqueness of the normal cocycle -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open KT3.IdealSequence
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {j k : J} {p : Y}

theorem order_of_normalized (N : Edges U Torus) (h : P.Normalized N) :
    ∀ j k p, p ∈ U j → p ∈ U k → (fun x => transition N j k p * P.w k x - P.w j x)
      =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] (fun x => P.w j x ^ 2) := by
  have hp := P.parallel_of_normalized N h
  have hu : P.UnitFrames := fun j k p hj hk => (hp j k).2 ⟨p,hj,hk⟩
  intro j k p hj hk
  have ht : transition N j k p ≠ 0 := norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  obtain ⟨u,hg,he⟩ := P.quadratic_at hu hj hk (t := transition N j k p)
    (by rw [h j k p hj hk,mul_inv_cancel₀ ht])
  have h₀ := (hg.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {x | P.w j x ≠ 0}))).isBigO_one ℂ
  have hb := (isBigO_refl (fun x => P.w j x ^ 2) _).mul h₀
  simp only [mul_one] at hb
  exact hb.congr' (Filter.EventuallyEq.symm (he.filter_mono nhdsWithin_le_nhds)) EventuallyEq.rfl

theorem normalized_iff_order (N : Edges U Torus) :
    P.Normalized N ↔ ∀ j k p, p ∈ U j → p ∈ U k →
      (fun x => transition N j k p * P.w k x - P.w j x)
      =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] (fun x => P.w j x ^ 2) :=
  ⟨P.order_of_normalized N,P.normalized_of_order N⟩

theorem unique_order (cov : iSup U = ⊤) (h : P.UnitFrames) :
    ∃! N : Edges U Torus, Cech.Closed N ∧
      ∀ j k p, p ∈ U j → p ∈ U k →
        (fun x => transition N j k p * P.w k x - P.w j x)
        =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] (fun x => P.w j x ^ 2) := by
  obtain ⟨N,⟨cl,hn⟩,uniq⟩ := P.unique_normalized cov h
  exact ⟨N,⟨cl,P.order_of_normalized N hn⟩,
    fun M hM => uniq M ⟨hM.1,P.normalized_of_order M hM.2⟩⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.order_of_normalized
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.normalized_iff_order
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.unique_order
