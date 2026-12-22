import JetRigidity
import DPVanishingCech

/-! # §2.4. The first nonlinear term of a system of type μ = m+1 -/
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

theorem transition_germ (N : Edges U Torus) (hj : p ∈ U j) (hk : p ∈ U k) :
    ∀ᶠ y in 𝓝 p, transition N j k y = transition N j k p := by
  let S : Set Y := (U j : Set Y) ∩ U k
  let z : S := ⟨p,hj,hk⟩
  let V := {y : S | Transition.value N j k y = Transition.value N j k z}
  have ho : IsOpen V := (Transition.value_local N j k) {Transition.value N j k z}
  have hv := ((show IsOpen S from (U j).isOpen.inter (U k).isOpen).isOpenMap_subtypeVal) V ho
  filter_upwards [hv.mem_nhds (show p ∈ Subtype.val '' V from ⟨z,rfl,rfl⟩)] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  exact congrArg ANNS.ChapterIII.UedaEstimate.point hv

/-- The initial product variable and the new defining function have
the same first derivative. Their leading coefficients agree. -/
def coeff (j k : J) (p : Y) : ℂ :=
  if e : p ∈ U j ∧ p ∈ U k then
    (h.glue j k p e.1 e.2).choose (i.val.base p) else 0

theorem read_coeff (hj : p ∈ U j) (hk : p ∈ U k) {a : X → ℂ}
    (ha : AX.Good a (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p),
      transition N j k p * u k x - u j x = P.w j x ^ (m+2) * a x) :
    coeff h j k p = a (i.val.base p) := by
  have hs := (h.glue j k p hj hk).choose_spec
  rw [coeff,dite_eq_left (show p ∈ U j ∧ p ∈ U k from ⟨hj,hk⟩)]
  apply sub_eq_zero.mp
  apply P.cancel_axis hj (Jet.sub hs.1 ha) (m+2)
  filter_upwards [hs.2,he] with x hx hy
  rw [mul_sub,← hx,← hy,sub_self]

theorem hol_coeff : Twist.HolPairs A U (coeff h) := by
  intro j k p hj hk
  obtain ⟨a,ha,he⟩ := h.glue j k p hj hk
  have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
    i.val.base.hom.continuous.continuousAt
  apply (ha.comp (Atlas.regular_of_morphism i p)).congr
  symm
  filter_upwards [(U j).isOpen.eventually_mem hj,(U k).isOpen.eventually_mem hk,
    ht.eventually ha.near,ht.eventually (eventually_eventually_nhds.mpr he),
    transition_germ N hj hk] with y hy hz hy' he' ht'
  exact read_coeff h hy hz hy' (by rw [ht']; exact he')

theorem expansion (hj : p ∈ U j) (hk : p ∈ U k) :
    ∃ a : X → ℂ, AX.Good a (i.val.base p) ∧ coeff h j k p = a (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p),
        transition N j k p * u k x = u j x + u j x ^ (m+2) * a x := by
  obtain ⟨b,hb,he⟩ := h.glue j k p hj hk
  obtain ⟨v,hv,hv1,hvu⟩ := P.jet_unit h hj
  have hn : v (i.val.base p) ≠ 0 := hv1.trans_ne one_ne_zero
  refine ⟨_,Jet.mul (Jet.pow (Jet.inv hv hn) (m+2)) hb,?_,?_⟩
  · rw [hv1,inv_one,one_pow,one_mul]
    exact read_coeff h hj hk hb he
  · filter_upwards [he,hvu,hv.continuousAt.eventually_ne hn] with x he' hx hn'
    rw [add_comm,← sub_eq_iff_eq_add,he',hx,mul_pow,inv_pow,mul_assoc,
      mul_inv_cancel_left₀ (pow_ne_zero _ hn')]

end
end KT3.CI.Ueda
#print axioms KT3.CI.Ueda.transition_germ
#print axioms KT3.CI.Ueda.read_coeff
#print axioms KT3.CI.Ueda.hol_coeff
#print axioms KT3.CI.Ueda.expansion
