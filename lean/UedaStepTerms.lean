import UedaOneStep

/-! # §2.4. The correction equation and the next order of the defining functions -/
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

variable {F : J → Y → ℂ} (hf : Hol A U F) {v : J → X → ℂ} (hv : InverseStep P m u F v)

include h hf hv in
theorem step_difference (hj : p ∈ U j) :
    ∃ a : X → ℂ, AX.Good a (i.val.base p) ∧ a (i.val.base p) = F j p ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), u j x - v j x = P.w j x ^ (m+2) * a x := by
  obtain ⟨b,hb,hb1,he⟩ := inverse_unit h hf hv hj
  refine ⟨_,Jet.mul (Jet.pow hb (m+2)) (lifted (P := P) hf hj),?_,?_⟩
  · rw [hb1,one_pow,one_mul,Function.comp_apply,P.retract hj]
  · filter_upwards [he,(hv j p hj).2.2] with x hx hx'
    rw [hx',add_sub_cancel_left,hx,mul_pow,mul_assoc,Function.comp_apply]

variable (hn : P.Normalized N)
include h hf hv hn in
theorem step_terms (hj : p ∈ U j) (hk : p ∈ U k) :
    ∃ r : X → ℂ, AX.Good r (i.val.base p) ∧
      r (i.val.base p) = coeff h j k p + F j p - (transition N j k p)⁻¹ ^ (m+1) * F k p ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p),
        transition N j k p * v k x - v j x = P.w j x ^ (m+2) * r x := by
  obtain ⟨a,ha,ha0,he⟩ := step_difference h hf hv hj
  obtain ⟨b,hb,hb0,hf'⟩ := step_difference h hf hv hk
  obtain ⟨c,hc,hc'⟩ := h.glue j k p hj hk
  refine ⟨_,Jet.sub (hc.add ha)
    (Jet.mul (Jet.constant (transition N j k p))
      (Jet.mul (Jet.pow (P.jet_factor hj hk) (m+2)) hb)),?_,?_⟩
  · rw [Pi.add_apply,read_coeff h hj hk hc hc',ha0,hb0,hn j k p hj hk,pow_succ _ (m+1),
      mul_comm _ (transition N j k p)⁻¹,mul_assoc,← mul_assoc (transition N j k p),
      mul_inv_cancel₀ (transition_ne N j k p),one_mul]
  · filter_upwards [he,hf',hc',(P.W j ⊓ P.W k).isOpen.eventually_mem
      (show i.val.base p ∈ P.W j ⊓ P.W k from
        ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩)] with x hj' hk' hx hx'
    rw [P.w_change j k x hx',mul_pow] at hk'
    rw [Pi.add_apply]
    linear_combination hx + hj' - transition N j k p * hk'

include h hf hv hn in
theorem step_system : P.JetSystem N m v := by
  refine ⟨fun j p hj => (hv j p hj).1,?_,?_⟩
  · intro j p hj
    obtain ⟨a,ha,_,he⟩ := step_difference h hf hv hj
    have ho : Jet.Order AX (i.val.base p) (P.w j) (m+2) (fun x => u j x - v j x) :=
      ⟨a,ha,he⟩
    apply ((h.linear j p hj).diff (ho.lower (P.jet_w hj) (by omega : 2 ≤ m+2))).congr
    filter_upwards with x
    ring
  · intro j k p hj hk
    obtain ⟨r,hr,_,he⟩ := step_terms h hf hv hn hj hk
    exact ⟨r,hr,he⟩

end
end KT3.CI.Ueda
#print axioms KT3.CI.Ueda.step_difference
#print axioms KT3.CI.Ueda.step_terms
#print axioms KT3.CI.Ueda.step_system
