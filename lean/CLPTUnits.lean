import JetType
import JetDivisionIdeal
import ExteriorEquation
import ProductPoleOverlap

/-! # Holomorphic numerators for the principal parts of an inverse power -/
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
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable {d m : ℕ} {u v : J → X → ℂ} {f g : Site U → ℕ → ℂ}
open KT3.Jet (Order)



theorem clpt_cancel (hi : ClosedEmbedding.Presentation i)
    {f : X → ℂ} (hf : AX.Good f (i.val.base p)) (hj : p ∈ U j)
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x * f x = 0) :
    ∀ᶠ x in 𝓝 (show X from i.val.base p), f x = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr he,hf.near,
    (P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj)] with x hx hfx hw
  by_cases ha : x ∈ Set.range i.val.base
  · obtain ⟨y,rfl⟩ := ha
    apply P.cancel_axis ((P.trace j y).mp hw) hfx 1
    simpa only [pow_one] using hx
  exact (mul_eq_zero.mp hx.self_of_nhds).resolve_left (eqn_ne hi (P.frame j) hw ha)

theorem clpt_units (hi : ClosedEmbedding.Presentation i) (hu : P.JetSystem N m u)
    (hj : p ∈ U j) (hk : p ∈ U k) {a b : X → ℂ}
    (ha : AX.Good a (i.val.base p)) (hb : AX.Good b (i.val.base p))
    (ea : ∀ᶠ x in 𝓝 (show X from i.val.base p), u j x = P.w j x * a x)
    (eb : ∀ᶠ x in 𝓝 (show X from i.val.base p), u k x = P.w k x * b x) :
    Order AX (i.val.base p) (P.w j) (m+1)
      (fun x => transition N j k p * b x - P.factor k j x * a x) := by
  obtain ⟨c,hc,h⟩ := hu.glue j k p hj hk
  have hg := P.jet_factor hk hj
  let f := fun x => transition N j k p * b x - P.factor k j x * a x -
    P.w j x ^ (m+1) * (P.factor k j x * c x)
  have hf : AX.Good f (i.val.base p) :=
    Jet.sub (Jet.sub (Jet.mul (Jet.constant _) hb) (Jet.mul hg ha))
      (Jet.mul (Jet.pow (P.jet_w hj) _) (Jet.mul hg hc))
  refine ⟨_,Jet.mul hg hc,?_⟩
  have hz : ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w k x * f x = 0 := by
    filter_upwards [h,ea,eb,(P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj),
      (P.W k).isOpen.eventually_mem ((P.trace k p).mpr hk)] with x hx hxj hxk h1 h2
    change transition N j k p * u k x - u j x = P.w j x ^ (m+1+1) * c x at hx
    rw [hxj,hxk,pow_succ, P.w_change k j x ⟨h2,h1⟩] at hx
    unfold f
    rw [P.w_change k j x ⟨h2,h1⟩]
    linear_combination hx
  exact (P.clpt_cancel hi hf hk hz).mono fun _ hx => sub_eq_zero.mp hx

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.clpt_cancel
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.clpt_units
