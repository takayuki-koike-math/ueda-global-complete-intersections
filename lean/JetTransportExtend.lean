import JetTransportGlue

/-! # Extending finite type from a subcover to every chart of the atlas -/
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

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {K : Type} {V : K → Opens Y} {a b : K} {i : J} {W Z : Opens Y}
    {D : HolomorphicCoordinates A N ι} {x y : PatchMap ι Y}


variable {M : Edges V Torus} {E : HolomorphicCoordinates A M ι} {u : System K ι Y}

/-- The small charts may have smaller domains and arbitrary index maps. -/
structure Subatlas (E : HolomorphicCoordinates A M ι) (D : HolomorphicCoordinates A N ι)
    (f : K → J) : Prop where
  sub : ∀ a, V a ≤ U (f a)
  scalar : ∀ a b p, p ∈ V a → p ∈ V b →
    transition M a b p = transition N (f a) (f b) p
  coord : ∀ a b p, p ∈ V a → p ∈ V b →
    change E a b =ᶠ[𝓝 (p,0)] change D (f a) (f b)

namespace Subatlas
variable {f : K → J} (s : Subatlas E D f)

include s in
omit [Nonempty ι] in
theorem error_iff (ha : p ∈ V a) (hb : p ∈ V b) :
    Near (transport D (f a) (f b) (u b)) (u a) p m ↔
      defect E.coordinates u a b p =O[𝓝 (p,0)] (fun q => ‖q.2‖ ^ (m+2)) := by
  rw [near_iff D (s.sub a ha) (s.sub b hb)]
  have he : defect E.coordinates u a b p =ᶠ[𝓝 (p,0)] (fun q =>
      transition N (f a) (f b) p • u b (D.base (f a) (f b) q) (D.normal (f a) (f b) q)
        - u a q.1 q.2) := by
    filter_upwards [s.coord a b p ha hb] with q hq
    change transition M a b p • u b (change E a b q).1 (change E a b q).2 - u a q.1 q.2 = _
    rw [s.scalar a b p ha hb,hq]
    rfl
  exact ⟨fun h => h.congr' he.symm EventuallyEq.rfl,fun h => h.congr' he EventuallyEq.rfl⟩

include s in
omit [Nonempty ι] in
theorem restrict_type {v : System J ι Y} (hv : OfType A D.coordinates m v) :
    OfType A E.coordinates m (fun a => v (f a)) := by
  refine ⟨fun a => (hv.tangent _).mono (s.sub a),?_⟩
  intro a b p ha hb
  apply (s.error_iff ha hb).mp
  apply (near_iff D (s.sub a ha) (s.sub b hb)).mpr
  exact hv.glue _ _ _ (s.sub a ha) (s.sub b hb)

include s in
theorem extend_type (hD : Coherent D) (cov : iSup V = ⊤) (hu : OfType A E.coordinates m u) :
    ∃ v, OfType A D.coordinates m v ∧ ∀ i a p, p ∈ U i → p ∈ V a →
      Near (transport D i (f a) (u a)) (v i) p m := by
  have one (i : J) : ∃ z, Tangent A (U i) z ∧
      ∀ a p, p ∈ U i → p ∈ V a → Near (transport D i (f a) (u a)) z p m := by
    refine glue_jet cov _ (fun a => tangent_transport D (hu.tangent a) (s.sub a)) ?_
    intro a b p hi ha hb
    have H := ((s.error_iff ha hb).mpr (hu.glue a b p ha hb)).map D hi (s.sub a ha)
    exact H.symm.trans (transport_comp hD hi (s.sub a ha) (s.sub b hb) _ _)
  choose v hv he using one
  refine ⟨v,⟨hv,?_⟩,he⟩
  intro i j p hi hj
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp (show p ∈ iSup V by rw [cov]; trivial)
  apply (near_iff D hi hj).mp
  exact ((he j a p hj ha).map D hi hj).symm.trans
    ((transport_comp hD hi hj (s.sub a ha) _ _).trans (he i a p hi ha))

include s in
theorem type_iff (hD : Coherent D) (cov : iSup V = ⊤) (m : ℕ) :
    (∃ u, IdealType A E.coordinates m u) ↔ ∃ v, IdealType A D.coordinates m v := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv,-⟩ := s.extend_type hD cov ((ideal_type_iff E.hol).mp hu)
    exact ⟨v,(ideal_type_iff D.hol).mpr hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,(ideal_type_iff E.hol).mpr (s.restrict_type ((ideal_type_iff D.hol).mp hv))⟩

include s in
theorem infinite_iff (hD : Coherent D) (cov : iSup V = ⊤) :
    IdealInfinite A E.coordinates ↔ IdealInfinite A D.coordinates :=
  forall_congr' (s.type_iff hD cov)

end Subatlas

end
end KT3.VectorJet
#print axioms KT3.VectorJet.Subatlas.error_iff
#print axioms KT3.VectorJet.Subatlas.restrict_type
#print axioms KT3.VectorJet.Subatlas.extend_type
#print axioms KT3.VectorJet.Subatlas.type_iff
#print axioms KT3.VectorJet.Subatlas.infinite_iff
