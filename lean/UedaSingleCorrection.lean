import UedaStepTerms
import UedaInverseClass

/-! # §2.4. The one-step correction in defining functions and in inverse powers -/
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

namespace KT3.CI.Ueda
noncomputable section
open KT3.SerreRestriction.StepTwo KT3.FlatPicard
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n m : ℕ} {P : ProductCover i U n} {N : Edges U Torus}
    {u : J → X → ℂ} (h : P.JetSystem N m u)
    {j k l : J} {p : Y}

theorem next_iff :
    P.JetSystem N (m+1) u ↔
      ∀ j k p, p ∈ U j → p ∈ U k → coeff h j k p = 0 := by
  constructor
  · intro h' j k p hj hk
    obtain ⟨b,hb,he⟩ := h'.glue j k p hj hk
    rw [read_coeff h hj hk (Jet.mul (P.jet_w hj) hb) ?_,P.jet_zero hj,zero_mul]
    filter_upwards [he] with x hx
    rw [hx,← mul_assoc,← pow_succ]
  · intro hz
    refine ⟨h.good,h.linear,?_⟩
    intro j k p hj hk
    obtain ⟨b,hb,he⟩ := h.glue j k p hj hk
    have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
      i.val.base.hom.continuous.continuousAt
    have h0 : ∀ᶠ y in 𝓝 p, b (i.val.base y) = 0 := by
      filter_upwards [(U j).isOpen.eventually_mem hj,(U k).isOpen.eventually_mem hk,
        ht.eventually hb.near,ht.eventually (eventually_eventually_nhds.mpr he),
        transition_germ N hj hk] with y hy hy' hb' he' heq
      exact (read_coeff h hy hy' hb' (by rw [heq]; exact he')).symm.trans (hz j k y hy hy')
    obtain ⟨r,hr,hv⟩ := P.divide_axis hj hb h0
    refine ⟨r,hr,?_⟩
    filter_upwards [he,hv] with x hx hv'
    rw [hx,hv',← mul_assoc,← pow_succ]

theorem improves_iff (hn : P.Normalized N) {F : J → Y → ℂ} (hf : Hol A U F)
    {v : J → X → ℂ} (hv : InverseStep P m u F v) :
    P.JetSystem N (m+1) v ↔ Corrects h F := by
  have hs := step_system h hf hv hn
  rw [next_iff hs,Corrects,and_iff_right hf]
  refine forall_congr' fun j => forall_congr' fun k => forall_congr' fun p =>
    forall_congr' fun hj => forall_congr' fun hk => ?_
  obtain ⟨r,hr,hr0,he⟩ := step_terms h hf hv hn hj hk
  rw [read_coeff hs hj hk hr he,hr0,sub_eq_zero,sub_eq_iff_eq_add]
  exact eq_comm

section
variable [CompactSpace X] [T2Space X] {q : ℕ}
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))
    {P : ProductCover i U (q+1)} (cov : iSup U = ⊤)
    (cl : Cech.Closed N) (hn : P.Normalized N) (h : P.JetSystem N m u)


/-- This is one correction of the given system. No common neighborhood
for infinitely many orders is presumed. -/
theorem single_correction :
    uedaClass hi bx by' cov cl hn h = 0 ↔
      ∃ (F : J → Y → ℂ) (v : J → X → ℂ), Hol A U F ∧ InverseStep P m u F v ∧
        P.JetSystem N (m+1) v ∧ ThroughConstant P N m u F := by
  rw [uedaClass_zero]
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨v,hv⟩ := inverse_step h hF.1
    exact ⟨F,v,hF.1,hv,(improves_iff h hn hF.1 hv).mpr hF,
      (through_constant_iff h F hF.1).mpr hF.2⟩
  · rintro ⟨F,v,hF,hv,hs,_⟩
    exact ⟨F,(improves_iff h hn hF hv).mp hs⟩

end

end
end KT3.CI.Ueda
#print axioms KT3.CI.Ueda.next_iff
#print axioms KT3.CI.Ueda.improves_iff
#print axioms KT3.CI.Ueda.single_correction
