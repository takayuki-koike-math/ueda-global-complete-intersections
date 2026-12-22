import PrincipalCorrection
import FixedLaurent

/-! # §4.1. The corrected meromorphic function and its overlap

The constant terms are extended by the two different product
projections. The corrected difference belongs to the ideal of the axis. -/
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

variable {R : J → X → ℂ} (h : Extends P N R) {j k : J} {p : Y}
    (f : J → Y → ℂ)

def lifted (P : ProductCover i U n) (N : Edges U Torus) (f : J → Y → ℂ)
    (j k : J) (p : Y) (x : X) : ℂ :=
  transition N j k p * f k (P.projectBase k x) - f j (P.projectBase j x)

def corrected (P : ProductCover i U n) (R : J → X → ℂ) (f : J → Y → ℂ)
    (j : J) (x : X) : ℂ := R j x + f j (P.projectBase j x)

theorem lift_good (hf : Hol A U f) (hj : p ∈ U j) (hk : p ∈ U k) :
    AX.Good (lifted P N f j k p) (i.val.base p) := by
  have good (l : J) (hl : p ∈ U l) : AX.Good (f l ∘ P.projectBase l) (i.val.base p) := by
    apply Atlas.Good.comp _ (P.regular ((P.trace l p).mpr hl))
    rw [P.retract hl]
    exact hf l p hl
  exact Jet.sub (Jet.mul (Jet.constant _) (good k hk)) (good j hj)

theorem constant_iff (hf : Hol A U f) :
    Corrects h f ↔ ∀ j k p, p ∈ U j → p ∈ U k →
      ∃ b : X → ℂ, AX.Good b (i.val.base p) ∧
        ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x ≠ 0 →
          transition N j k p * corrected P R f k x - corrected P R f j x = P.w j x * b x := by
  constructor
  · intro hc j k p hj hk
    obtain ⟨g,hg,he⟩ := h j k p hj hk
    let q := fun x => g x + lifted P N f j k p x
    have hq : AX.Good q (i.val.base p) := hg.add (lift_good f hf hj hk)
    have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
      i.val.base.hom.continuous.continuousAt
    have hz : ∀ᶠ y in 𝓝 p, q (i.val.base y) = 0 := by
      filter_upwards [(U j).isOpen.eventually_mem hj,(U k).isOpen.eventually_mem hk,
        ht.eventually hg.near,ht.eventually (eventually_eventually_nhds.mpr he),
        Ueda.transition_germ N hj hk] with y hy hy' hg' he' ht'
      have hv := read_gamma h hy hy' hg' (by rw [ht']; exact he')
      dsimp only [q,lifted]
      rw [← hv,P.retract hy,P.retract hy',← ht',hc.2 j k y hy hy',add_neg_cancel]
    obtain ⟨b,hb,hbe⟩ := P.divide_axis hj hq hz
    refine ⟨b,hb,?_⟩
    filter_upwards [he,hbe] with x hx hx'
    intro hn
    rw [← hx']
    dsimp only [q,lifted,corrected]
    rw [hx hn]
    ring
  · intro hc
    refine ⟨hf,?_⟩
    intro j k p hj hk
    obtain ⟨b,hb,he⟩ := hc j k p hj hk
    have hg := Jet.sub (Jet.mul (P.jet_w hj) hb) (lift_good (P := P) (N := N) f hf hj hk)
    have hv := read_gamma h hj hk hg (by
      filter_upwards [he] with x hx
      intro hn
      rw [← hx hn]
      dsimp only [corrected,lifted]
      ring)
    rw [hv,P.jet_zero hj,zero_mul,zero_sub,neg_neg,lifted,P.retract hj,P.retract hk]

theorem overlap (hf : Corrects h f) (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
    (fun x => transition N j k p * corrected P R f k x - corrected P R f j x)
      =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j := by
  obtain ⟨b,hb,he⟩ := (constant_iff h f hf.1).mp hf j k p hj hk
  exact Leading.GeometricOverlap.isBigO_of_quotient hb.continuousAt he

end
end KT3.CI.Principal
#print axioms KT3.CI.Principal.lift_good
#print axioms KT3.CI.Principal.constant_iff
#print axioms KT3.CI.Principal.overlap
