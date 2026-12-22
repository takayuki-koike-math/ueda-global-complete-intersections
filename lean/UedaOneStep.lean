import HypersurfaceUedaClass
import JetInverseLocal

/-! # §2.4. The single inverse correction and the first improved jet -/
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

/-- The inverse polynomial in this step has only one nonlinear term. -/
def InverseStep (P : ProductCover i U n) (m : ℕ) (u : J → X → ℂ)
    (F : J → Y → ℂ) (v : J → X → ℂ) : Prop :=
  ∀ j p, p ∈ U j → AX.Good (v j) (i.val.base p) ∧ v j (i.val.base p) = 0 ∧
    ∀ᶠ x in 𝓝 (show X from i.val.base p),
      u j x = v j x + v j x ^ (m+2) * F j (P.projectBase j x)

variable {F : J → Y → ℂ} (hf : Hol A U F) {v : J → X → ℂ}

include hf in
theorem lifted (hj : p ∈ U j) :
    AX.Good (F j ∘ P.projectBase j) (i.val.base p) := by
  apply Atlas.Good.comp _ (P.regular ((P.trace j p).mpr hj))
  rw [P.retract hj]
  exact hf j p hj

include h hf in
theorem inverse_step : ∃ v, InverseStep P m u F v := by
  let a (j : J) (l : ℕ) : X → ℂ :=
    if l = m+1 then F j ∘ P.projectBase j else fun _ => 0
  refine ⟨fun j => JetInverse.root (u j) (a j) (m+1),?_⟩
  intro j p hj
  have ha (l : ℕ) (_hl : l ∈ Finset.Icc 1 (m+1)) : AX.Good (a j l) (i.val.base p) := by
    by_cases hl : l = m+1
    · simpa only [a,ite_eq_left hl] using lifted (P := P) hf hj
    · simp only [a,ite_eq_right hl]
      exact Jet.constant _
  obtain ⟨hv,hz,_⟩ := JetInverse.on_atlas (h.good j p hj) (P.jet_origin h hj) ha
  refine ⟨hv,hz,?_⟩
  filter_upwards [JetInverse.on_graph (h.good j p hj) (P.jet_origin h hj) ha hv hz] with x hx
  have he := (hx.mpr rfl).symm
  rw [Finset.sum_eq_single_of_mem (m+1) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    (fun l _ hl => by simp [a,hl])] at he
  simpa only [a,ite_true,Function.comp_apply,mul_comm] using he

include hf in
theorem inverse_estimate (hv : InverseStep P m u F v) (hj : p ∈ U j) :
    (fun x => 1 / (((m+1:ℕ):ℂ) * v j x ^ (m+1)) -
      1 / (((m+1:ℕ):ℂ) * u j x ^ (m+1)) - F j (P.projectBase j x))
      =O[𝓝[{x | u j x ≠ 0}] (show X from i.val.base p)] u j :=
  UedaExpansion.correction_asymptotic (Nat.succ_pos m) (hv j p hj).1
    (lifted (P := P) hf hj) (hv j p hj).2.1 (hv j p hj).2.2

include h hf in
theorem inverse_unit (hv : InverseStep P m u F v) (hj : p ∈ U j) :
    ∃ a : X → ℂ, AX.Good a (i.val.base p) ∧ a (i.val.base p) = 1 ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), v j x = P.w j x * a x := by
  obtain ⟨b,hb,hb1,hbu⟩ := P.jet_unit h hj
  obtain ⟨hw,hz,he⟩ := hv j p hj
  let c (x : X) := 1 + v j x ^ (m+1) * F j (P.projectBase j x)
  have hc : AX.Good c (i.val.base p) :=
    (Jet.constant 1).add (Jet.mul (Jet.pow hw _) (lifted (P := P) hf hj))
  have hc1 : c (i.val.base p) = 1 := by simp [c,hz]
  have hn := hc1.trans_ne one_ne_zero
  refine ⟨_,Jet.mul hb (Jet.inv hc hn),by rw [hb1,hc1,inv_one,mul_one],?_⟩
  filter_upwards [hbu,he,hc.continuousAt.eventually_ne hn] with x hx he' hn'
  rw [← mul_assoc,← hx,← div_eq_mul_inv,eq_div_iff hn',he']
  unfold c
  ring

end
end KT3.CI.Ueda
#print axioms KT3.CI.Ueda.lifted
#print axioms KT3.CI.Ueda.inverse_step
#print axioms KT3.CI.Ueda.inverse_estimate
#print axioms KT3.CI.Ueda.inverse_unit
