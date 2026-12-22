import UedaLeadingTerm
import UedaLaurentCorrection

/-! # §2.4. Gluing inverse powers through the constant term -/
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

/-- Write μ = m+1. These inverse powers are evaluated off the divisor. -/
def inverseDiff (N : Edges U Torus) (m : ℕ) (u : J → X → ℂ) (j k : J) (p : Y) (x : X) : ℂ :=
  normalized (m+1) (transition N j k p * u k x) - normalized (m+1) (u j x)

theorem inverse_extension (hj : p ∈ U j) (hk : p ∈ U k) :
    ∃ g : X → ℂ, AX.Good g (i.val.base p) ∧
      (∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 → g x = inverseDiff N m u j k p x) ∧
      g (i.val.base p) = -coeff h j k p := by
  obtain ⟨a,ha,hc,he⟩ := expansion h hj hk
  obtain ⟨v,hv,hv1,hvu⟩ := P.jet_unit h hj
  obtain ⟨q,hq,hq0,hqe,_,_⟩ := normalized_correction (w := fun x => transition N j k p * u k x)
    (Nat.succ_pos m) (h.good j p hj) ha (P.jet_origin h hj) he
  refine ⟨fun x => 0 - q x,Jet.sub (Jet.constant 0) hq,?_,by simp only [zero_sub,hq0,hc]⟩
  filter_upwards [hqe,hvu,hv.continuousAt.eventually_ne (hv1.trans_ne one_ne_zero)] with x h1 h2 h3
  intro hx
  have hn : u j x ≠ 0 := h2.trans_ne (mul_ne_zero hx h3)
  rw [← h1 (Or.inl hn),zero_sub,neg_sub]
  rfl

private theorem read_extension (hj : p ∈ U j) {g g' : X → ℂ}
    (hg : AX.Good g (i.val.base p)) (hg' : AX.Good g' (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 → g x = g' x) :
    g (i.val.base p) = g' (i.val.base p) := by
  apply sub_eq_zero.mp
  apply P.cancel_axis hj (Jet.sub hg hg') 1
  filter_upwards [he] with x hx
  by_cases hz : P.w j x = 0
  · rw [pow_one,hz,zero_mul]
  · rw [hx hz,sub_self,mul_zero]

theorem inverse_value (hj : p ∈ U j) (hk : p ∈ U k) {g : X → ℂ}
    (hg : AX.Good g (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p),
      P.w j x ≠ 0 → g x = inverseDiff N m u j k p x) :
    g (i.val.base p) = -coeff h j k p := by
  obtain ⟨q,hq,hqe,hq0⟩ := inverse_extension h hj hk
  refine Eq.trans (read_extension (P := P) hj hg hq ?_) hq0
  filter_upwards [he,hqe] with x h1 h2
  exact fun hx => (h1 hx).trans (h2 hx).symm

/-- Extend both corrections by the retractions of the product charts.
The transition on the overlap is locally constant along the base. -/
def liftDiff (P : ProductCover i U n) (N : Edges U Torus) (m : ℕ) (F : J → Y → ℂ)
    (j k : J) (p : Y) (x : X) : ℂ :=
  (transition N j k p)⁻¹ ^ (m+1) * F k (P.projectBase k x) - F j (P.projectBase j x)

/-- The principal parts and the constant terms glue exactly when the
overlap difference extends holomorphically and belongs to the ideal of Y. -/
def ThroughConstant (P : ProductCover i U n) (N : Edges U Torus) (m : ℕ)
    (u : J → X → ℂ) (F : J → Y → ℂ) : Prop :=
  ∀ j k p, p ∈ U j → p ∈ U k → ∃ g : X → ℂ, AX.Good g (i.val.base p) ∧
    (∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 →
      g x = inverseDiff N m u j k p x + liftDiff P N m F j k p x) ∧
    Jet.Order AX (i.val.base p) (P.w j) 1 g

variable (F : J → Y → ℂ) (hf : Hol A U F)

include hf in
private theorem lift_good (N : Edges U Torus) (m : ℕ) (hj : p ∈ U j) (hk : p ∈ U k) :
    AX.Good (liftDiff P N m F j k p) (i.val.base p) := by
  have good (l : J) (hl : p ∈ U l) : AX.Good (F l ∘ P.projectBase l) (i.val.base p) := by
    apply Atlas.Good.comp _ (P.regular ((P.trace l p).mpr hl))
    rw [P.retract hl]
    exact hf l p hl
  exact Jet.sub (Jet.mul (Jet.constant _) (good k hk)) (good j hj)

include hf in
theorem through_constant_iff :
    ThroughConstant P N m u F ↔
      ∀ j k p, p ∈ U j → p ∈ U k →
        (transition N j k p)⁻¹ ^ (m+1) * F k p - F j p = coeff h j k p := by
  constructor
  · intro hglue j k p hj hk
    obtain ⟨g,hg,he,b,_,hb⟩ := hglue j k p hj hk
    have hg0 : g (i.val.base p) = 0 := by
      rw [hb.self_of_nhds,pow_one,P.jet_zero hj,zero_mul]
    have hv := inverse_value h hj hk (Jet.sub hg (lift_good F hf N m hj hk (P := P))) (by
      filter_upwards [he] with x hx
      intro hn
      rw [hx hn,add_sub_cancel_right])
    rw [hg0,zero_sub,neg_inj,liftDiff,P.retract hj,P.retract hk] at hv
    exact hv
  · intro hc j k p hj hk
    obtain ⟨g,hg,he,_⟩ := inverse_extension h hj hk
    let q := fun x => g x + liftDiff P N m F j k p x
    have hq : AX.Good q (i.val.base p) := hg.add (lift_good F hf N m hj hk)
    refine ⟨q,hq,?_,?_⟩
    · filter_upwards [he] with x hx
      intro hn
      dsimp only [q]
      rw [hx hn]
    have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
      i.val.base.hom.continuous.continuousAt
    have hz : ∀ᶠ y in 𝓝 p, q (i.val.base y) = 0 := by
      filter_upwards [(U j).isOpen.eventually_mem hj,(U k).isOpen.eventually_mem hk,
        ht.eventually hg.near,ht.eventually (eventually_eventually_nhds.mpr he),
        transition_germ N hj hk] with y hy hy' hg' he' ht'
      change transition N j k y = transition N j k p at ht'
      have hv := inverse_value h hy hy' hg' (by
        simp only [inverseDiff,ht']
        exact he')
      dsimp only [q,liftDiff]
      rw [hv,P.retract hy,P.retract hy',← ht',hc j k y hy hy',neg_add_cancel]
    obtain ⟨b,hb,hbe⟩ := P.divide_axis hj hq hz
    exact ⟨b,hb,by simpa only [pow_one] using hbe⟩

end
end KT3.CI.Ueda

#print axioms KT3.CI.Ueda.inverse_extension
#print axioms KT3.CI.Ueda.inverse_value
#print axioms KT3.CI.Ueda.through_constant_iff
