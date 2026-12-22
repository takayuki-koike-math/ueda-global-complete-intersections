import UedaLeadingTerm

/-! # §4.1. The cocycle of a family of principal parts

On overlaps we only use that the difference extends holomorphically.
Its value along the axis is independent of the chosen extension.
-/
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

namespace KT3.CI.Principal
noncomputable section
open KT3.SerreRestriction.StepTwo KT3.FlatPicard
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} {P : ProductCover i U n} {N : Edges U Torus}

/-- On the punctured neighborhoods the transition is the constant value
at the given point of the axis, in accordance with the flat frames. -/
def Extends (P : ProductCover i U n) (N : Edges U Torus) (R : J → X → ℂ) : Prop :=
  ∀ j k p, p ∈ U j → p ∈ U k → ∃ g : X → ℂ, AX.Good g (i.val.base p) ∧
    ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 →
      g x = transition N j k p * R k x - R j x

variable {R : J → X → ℂ} (h : Extends P N R) {j k : J} {p : Y}

def gamma (j k : J) (p : Y) : ℂ :=
  if e : p ∈ U j ∧ p ∈ U k then
    (h j k p e.1 e.2).choose (i.val.base p) else 0

theorem read_gamma (hj : p ∈ U j) (hk : p ∈ U k) {a : X → ℂ}
    (ha : AX.Good a (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 →
      a x = transition N j k p * R k x - R j x) :
    gamma h j k p = a (i.val.base p) := by
  have hs := (h j k p hj hk).choose_spec
  rw [gamma,dite_eq_left (show p ∈ U j ∧ p ∈ U k from ⟨hj,hk⟩)]
  apply sub_eq_zero.mp
  apply P.cancel_axis hj (Jet.sub hs.1 ha) 1
  filter_upwards [hs.2,he] with x hx hy
  by_cases hz : P.w j x = 0
  · rw [pow_one,hz,zero_mul]
  · rw [hx hz,hy hz,sub_self,mul_zero]

theorem hol_gamma : Twist.HolPairs A U (gamma h) := by
  intro j k p hj hk
  obtain ⟨a,ha,he⟩ := h j k p hj hk
  have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
    i.val.base.hom.continuous.continuousAt
  apply (ha.comp (Atlas.regular_of_morphism i p)).congr
  symm
  filter_upwards [(U j).isOpen.eventually_mem hj,(U k).isOpen.eventually_mem hk,
    ht.eventually ha.near,ht.eventually (eventually_eventually_nhds.mpr he),
    Ueda.transition_germ N hj hk] with y hy hz hy' he' ht'
  exact read_gamma h hy hz hy' (by rw [ht']; exact he')

theorem cocycle (cl : Cech.Closed N) : Twist.Relation N (gamma h) := by
  intro j k l p hj hk hl
  obtain ⟨a,ha,he⟩ := h j k p hj hk
  obtain ⟨b,hb,hf⟩ := h k l p hk hl
  let r (x : X) := transition N j k p * b x + a x
  have hr : AX.Good r (i.val.base p) := (Jet.mul (Jet.constant _) hb).add ha
  have heq : ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 →
      r x = transition N j l p * R l x - R j x := by
    filter_upwards [he,hf,(P.W k ⊓ P.W j).isOpen.eventually_mem
      (show i.val.base p ∈ P.W k ⊓ P.W j from
        ⟨(P.trace k p).mpr hk,(P.trace j p).mpr hj⟩)] with x h₁ h₂ hx
    intro hn
    have hn' : P.w k x ≠ 0 := by
      intro hz
      exact hn (by rw [P.w_change k j x hx,hz,mul_zero])
    rw [← transition_mul cl j k l p hj hk hl]
    dsimp only [r]
    rw [h₁ hn,h₂ hn']
    ring
  rw [read_gamma h hj hk ha he,read_gamma h hk hl hb hf,read_gamma h hj hl hr heq]
  dsimp only [r]
  ring

end
end KT3.CI.Principal
#print axioms KT3.CI.Principal.read_gamma
#print axioms KT3.CI.Principal.hol_gamma
#print axioms KT3.CI.Principal.cocycle
