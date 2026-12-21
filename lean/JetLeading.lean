import JetType

/-! # Reading the leading coefficient along the divisor -/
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

variable {a : J → X → ℂ}

def jetLead (h : P.Along d a) (s : Site U) : ℂ :=
  (h s.1 s.2.val s.2.property).choose (i.val.base s.2.val)

theorem jet_read (h : P.Along d a) (hj : p ∈ U j) {b : X → ℂ}
    (hb : AX.Good b (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p), a j x = P.w j x ^ d * b x) :
    P.jetLead h ⟨j,p,hj⟩ = b (i.val.base p) := by
  have hb' := (h j p hj).choose_spec
  apply sub_eq_zero.mp
  apply P.cancel_axis hj (Jet.sub hb'.1 hb) d
  filter_upwards [hb'.2,he] with x hx hy
  rw [mul_sub,← hx,← hy,sub_self]

theorem jet_near (h : P.Along d a) (hj : p ∈ U j) {b : X → ℂ}
    (hb : AX.Good b (i.val.base p))
    (he : ∀ᶠ x in 𝓝 (show X from i.val.base p), a j x = P.w j x ^ d * b x) :
    readBase (P.jetLead h) j =ᶠ[𝓝 p] b ∘ i.val.base := by
  have ht : Tendsto (show Y → X from i.val.base) (𝓝 p) (𝓝 (show X from i.val.base p)) :=
    i.val.base.hom.continuous.continuousAt
  filter_upwards [(U j).isOpen.eventually_mem hj,ht.eventually hb.near,
    ht.eventually (eventually_eventually_nhds.mpr he)] with y hy hby hey
  rw [readBase,dite_eq_left (show y ∈ U j from hy)]
  exact P.jet_read h hy hby hey

theorem jet_hol (h : P.Along d a) : Hol A U (readBase (P.jetLead h)) := by
  intro j p hj
  obtain ⟨b,hb,he⟩ := h j p hj
  exact (hb.comp (Atlas.regular_of_morphism i p)).congr (P.jet_near h hj hb he).symm

theorem raise_order (h : P.Along d a) (hz : ∀ s, P.jetLead h s = 0) :
    P.Along (d+1) a := by
  intro j p hj
  obtain ⟨b,hb,he⟩ := h j p hj
  have h0 : ∀ᶠ y in 𝓝 p, b (i.val.base y) = 0 := by
    filter_upwards [P.jet_near h hj hb he,(U j).isOpen.eventually_mem hj] with y h1 h2
    change (b ∘ i.val.base) y = 0
    rw [← h1,readBase,
      dite_eq_left (show y ∈ U j from h2),hz]
  obtain ⟨g,hg,he'⟩ := P.divide_axis hj hb h0
  refine ⟨g,hg,?_⟩
  filter_upwards [he,he'] with x h1 h2
  rw [h1,h2,pow_succ,mul_assoc]

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_read
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_near
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_hol
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.raise_order
