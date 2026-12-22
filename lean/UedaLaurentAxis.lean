import UedaLaurentGlue

/-! # §2.4. The Laurent estimate in the current defining variable -/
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
    {j k : J} {p : Y}

open UedaExpansion

/-- Reading the coefficient with the current defining function in the
denominator gives the same result as the initial product coordinate. -/
theorem expansion_value (hj : p ∈ U j) (hk : p ∈ U k) {a : X → ℂ}
    (ha : AX.Good a (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p),
      transition N j k p * u k x = u j x + u j x ^ (m+2) * a x) :
    coeff h j k p = a (i.val.base p) := by
  obtain ⟨v,hv,hv1,hvu⟩ := P.jet_unit h hj
  have hv' := read_coeff h hj hk (Jet.mul (Jet.pow hv (m+2)) ha) (by
    filter_upwards [he,hvu] with x hx hy
    rw [hx,add_sub_cancel_left,hy,mul_pow,mul_assoc])
  rw [hv1,one_pow,one_mul] at hv'
  exact hv'

/-- On a product chart, use f_{jk,μ+1}(z_j) itself as the constant
coefficient. Both the punctured germ and the error use the current
defining function u_j of type μ = m+1. -/
theorem laurent_asymptotic (hj : p ∈ U j) (hk : p ∈ U k) :
    (fun x => 1 / (transition N j k p * u k x)^(m+1) - 1 / (u j x)^(m+1) -
      (-((m+1:ℕ):ℂ) * coeff h j k (P.projectBase j x)))
      =O[𝓝[{x : X | u j x ≠ 0}] (show X from i.val.base p)] u j := by
  obtain ⟨a,ha,_,he⟩ := expansion h hj hk
  apply inverse_asymptotic (A := AX) (x := i.val.base p) (w := u j)
    (a := a) (v := fun y => transition N j k p * u k y) (f := coeff h j k ∘ P.projectBase j)
    (Nat.succ_pos m) (h.good j p hj) ha (P.jet_origin h hj) he
  have hg : AX.Good (coeff h j k ∘ P.projectBase j) (i.val.base p) := by
    apply Atlas.Good.comp _ (P.regular ((P.trace j p).mpr hj))
    rw [P.retract hj]
    exact hol_coeff h j k p hj hk
  have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
    i.val.base.hom.continuous.continuousAt
  have hz : ∀ᶠ y in 𝓝 p, a (i.val.base y) - (coeff h j k ∘ P.projectBase j) (i.val.base y) = 0 := by
    filter_upwards [(U j).isOpen.eventually_mem hj,(U k).isOpen.eventually_mem hk,
      ht.eventually ha.near,ht.eventually (eventually_eventually_nhds.mpr he),
      transition_germ N hj hk] with y hy hy' ha' he' ht'
    have hv := expansion_value h hy hy' ha' (by rw [ht']; exact he')
    rw [Function.comp_apply,P.retract hy,hv,sub_self]
  obtain ⟨b,hb,hbe⟩ := P.divide_axis hj (Jet.sub ha hg) hz
  obtain ⟨v,hv,hv1,hvu⟩ := P.jet_unit h hj
  have hn := hv1.trans_ne one_ne_zero
  refine ⟨_,Jet.mul (Jet.inv hv hn) hb,?_⟩
  filter_upwards [hbe,hvu,hv.continuousAt.eventually_ne hn] with x he' hu hne
  rw [he',pow_one,hu,mul_assoc,mul_inv_cancel_left₀ hne]

end
end KT3.CI.Ueda

#print axioms KT3.CI.Ueda.expansion_value
#print axioms KT3.CI.Ueda.laurent_asymptotic
