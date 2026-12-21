import Lemma24CompleteIntersection

/-! # Characterization using only the ambient equations of Lemma 2.4 -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


namespace Cover
variable (P : Cover D n U) {F : Coefficients U (Fin r)}

/-- One equation on germs in X for each truncation. Agreement of the
different choices and the other inverse equation are conclusions. -/
def Equations (F : Coefficients U (Fin r)) : Prop :=
  Holomorphic A F ∧ ∀ m : ℕ, ∃ u, P.AmbientType (m+1) u ∧
    ∀ j p, p ∈ U j → ∀ᶠ x in 𝓝 (i.val.base p),
      truncated F m j ((P.chart j).toProd x).1 (u j x) = D.w (P.g j) x

theorem formal_of_equations (hi : ClosedEmbedding.Presentation i)
    (h : P.Equations F) : Formal A P.changes.coordinates F := by
  refine ⟨h.1,?_⟩
  intro m
  obtain ⟨u,hu,he⟩ := h.2 m
  have ht := (ideal_type_iff P.changes.hol).mp (P.to_local_type hi hu)
  refine ⟨P.toLocal u,ht,?_⟩
  intro j
  refine ⟨ht.tangent j,?_⟩
  intro p hp
  let v := P.toLocal u j
  let b := truncated F m j
  have eq : ∀ᶠ z in 𝓝 (0 : H r), b p (v p z) = z := by
    have hs : Tendsto (fun z : H r => (p,z)) (𝓝 0) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hs.eventually ((P.chart j).to_from hp),
      hs.eventually (((P.chart j).from_tendsto hp).eventually (he j p hp)),
      hs.eventually (P.on_fiber hp)] with z hz hz' hz''
    rw [hz,hz''] at hz'
    exact hz'
  obtain ⟨w,hw,ew⟩ := inverse_patch (ht.tangent j)
  filter_upwards [eq,ew p hp,(tangent_limit hw hp).eventually eq] with z hz he' h'
  change b p (v p z) = z ∧ v p (b p z) = z
  have e : v p (w p z) = z := he'.1
  rw [e] at h'
  exact ⟨hz,by rw [h',e]⟩

theorem equations_of_stages (hf : Holomorphic A F) (h : P.AmbientStages F) :
    P.Equations F := by
  refine ⟨hf,?_⟩
  intro m
  obtain ⟨u,W,hu,_,he,hg,_⟩ := h m
  refine ⟨u,hu,?_⟩
  intro j p hp
  filter_upwards [(W j).isOpen.eventually_mem ((he j p).mpr hp)] with x hx
  exact (hg j x hx).2.2.2.1

variable [CompactSpace Y] [ConnectedSpace Y] [NeZero r]

theorem equations_iff (hi : ClosedEmbedding.Presentation i) (cov : iSup U = ⊤)
    (nt : NonTorsion i D.inv) :
    P.Equations F ↔ Formal A P.changes.coordinates F := by
  refine ⟨P.formal_of_equations hi,fun hf => ?_⟩
  have inf : IdealInfinite A P.changes.coordinates := by
    apply (ideal_infinite_iff P.changes.hol).mpr
    intro m
    obtain ⟨v,hv,_⟩ := hf.stage m
    exact ⟨v,hv⟩
  exact P.equations_of_stages hf.hol (P.ambient_stages hi ((P.formal cov nt inf).2 _ hf))

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.formal_of_equations
#print axioms KT3.CI.Cover.equations_of_stages
#print axioms KT3.CI.Cover.equations_iff
