import CLPTUnits

/-! # Congruence of numerator germs, including the constant Laurent coefficient -/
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



theorem clpt_pow {x : X} {w a b : X → ℂ} (ha : AX.Good a x) (hb : AX.Good b x)
    (h : Order AX x w d (fun y => a y - b y)) (l : ℕ) :
    Order AX x w d (fun y => a y ^ l - b y ^ l) := by
  induction l with
  | zero => exact Jet.Order.of_zero (Eventually.of_forall fun y => by simp)
  | succ l ih =>
    refine ((ih.times ha).diff (h.times (Jet.sub (Jet.constant 0) (Jet.pow hb l)))).congr ?_
    filter_upwards with y
    ring

theorem clpt_overlap (hi : ClosedEmbedding.Presentation i) (hu : P.JetSystem N m u)
    (hj : p ∈ U j) (hk : p ∈ U k) {a b : X → ℂ}
    (ha : AX.Good a (i.val.base p)) (hb : AX.Good b (i.val.base p))
    (na : a (i.val.base p) ≠ 0) (nb : b (i.val.base p) ≠ 0)
    (ea : ∀ᶠ x in 𝓝 (show X from i.val.base p), u j x = P.w j x * a x)
    (eb : ∀ᶠ x in 𝓝 (show X from i.val.base p), u k x = P.w k x * b x) :
    Order AX (i.val.base p) (P.w j) (m+1)
      (fun x => (a x)⁻¹ ^ m -
        ((transition N j k p)⁻¹ ^ m * P.factor k j x ^ m) * (b x)⁻¹ ^ m) := by
  let t := transition N j k p
  have ht : t ≠ 0 := transition_ne N j k p
  have ha' := Jet.inv ha na
  have hb' := Jet.inv hb nb
  have he : Order AX (i.val.base p) (P.w j) (m+1)
      (fun x => (a x)⁻¹ - t⁻¹ * P.factor k j x * (b x)⁻¹) := by
    have h := P.clpt_units hi hu hj hk ha hb ea eb
    refine (h.times (Jet.mul (Jet.mul (Jet.constant t⁻¹) ha') hb')).congr ?_
    filter_upwards [ha.continuousAt.eventually_ne na,hb.continuousAt.eventually_ne nb] with x hx hy
    change t⁻¹ * (a x)⁻¹ * (b x)⁻¹ * (t * b x - P.factor k j x * a x) = _
    field_simp
  refine (clpt_pow ha' (Jet.mul (Jet.mul (Jet.constant t⁻¹) (P.jet_factor hk hj)) hb') he m).congr ?_
  filter_upwards with x
  rw [mul_pow,mul_pow]

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.clpt_pow
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.clpt_overlap
