import UedaLeadingTerm

/-! # §2.4. The Ueda cocycle on triple intersections and its class in sheaf cohomology -/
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

variable (cl : Cech.Closed N) (hn : P.Normalized N)
include cl hn in
theorem cocycle : Twist.Relation (negative N (m+1)) (coeff h) := by
  intro j k l p hj hk hl
  obtain ⟨a,ha,he⟩ := h.glue j k p hj hk
  obtain ⟨b,hb,hf⟩ := h.glue k l p hk hl
  let t := transition N j k p
  let r (x : X) := t * (P.factor j k x ^ (m+2) * b x) + a x
  have hr : AX.Good r (i.val.base p) :=
    (Jet.mul (Jet.constant t) (Jet.mul (Jet.pow (P.jet_factor hj hk) _) hb)).add ha
  have heq : ∀ᶠ x in 𝓝 (show X from i.val.base p),
      transition N j l p * u l x - u j x = P.w j x ^ (m+2) * r x := by
    filter_upwards [he,hf,(P.W j ⊓ P.W k).isOpen.eventually_mem
      (show i.val.base p ∈ P.W j ⊓ P.W k from
        ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩)] with x h₁ h₂ hx
    rw [P.w_change j k x hx,mul_pow] at h₂
    rw [← transition_mul cl j k l p hj hk hl]
    unfold r t
    linear_combination h₁ + transition N j k p * h₂
  rw [read_coeff h hj hk ha he,read_coeff h hk hl hb hf,read_coeff h hj hl hr heq,
    negative_transition]
  unfold r t
  rw [hn j k p hj hk,pow_succ _ (m+1),mul_comm _ (transition N j k p)⁻¹,
    mul_assoc,← mul_assoc (transition N j k p),mul_inv_cancel₀ (transition_ne N j k p),one_mul]
  ring

variable {M : Modules.Mod A.object.space.toRingedSpace}
    (b : ∀ j, Descent.Frame M (U j)) (cov : iSup U = ⊤)
    (hb : UedaEstimate.Bundle.Presents (R := A.object) b cov (negative N (m+1)))

/-- In the conormal power frames this is the class of
f_{jk,μ+1} (dw_j)^μ. The target is the first right-derived group. -/
def obstruction : CechOne.HOne M :=
  Twist.derived A b cov hb (hol_coeff h) (cocycle h cl hn)

def Corrects (F : J → Y → ℂ) : Prop :=
  Hol A U F ∧ ∀ j k y, y ∈ U j → y ∈ U k →
    (transition N j k y)⁻¹ ^ (m+1) * F k y - F j y = coeff h j k y

theorem zero_iff :
    obstruction h cl hn b cov hb = 0 ↔ ∃ F, Corrects h F := by
  rw [obstruction,Twist.derived_zero]
  simp only [Twist.Resolves,Corrects,negative_transition]

end
end KT3.CI.Ueda
#print axioms KT3.CI.Ueda.cocycle
#print axioms KT3.CI.Ueda.obstruction
#print axioms KT3.CI.Ueda.zero_iff
