import JetTransport

/-! # Composition of transports on a common atlas -/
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
set_option maxHeartbeats 540000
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


/-- The changes need only compose as germs, and the base is allowed to move. -/
structure Coherent (D : HolomorphicCoordinates A N ι) : Prop where
  closed : Cech.Closed N
  comp : ∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k →
    ∀ᶠ q in 𝓝 (p,(0 : ι → ℂ)), change D j k (change D i j q) = change D i k q

variable {z : PatchMap ι Y}
omit [Nonempty ι] in
theorem Near.symm (h : Near x y p m) : Near y x p m := by
  unfold Near at *
  exact h.neg_left.congr' (Eventually.of_forall fun _ => neg_sub _ _) EventuallyEq.rfl

omit [Nonempty ι] in
theorem Near.trans (h : Near x y p m) (h' : Near y z p m) : Near x z p m := by
  unfold Near at *
  exact (h.add h').congr' (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _) EventuallyEq.rfl

omit [Nonempty ι] in
theorem Near.slice (h : Near x y p m) : Close (x p) (y p) m := by
  have hs : Tendsto (fun v : ι → ℂ => (p,v)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  unfold Near at h
  have he := h.comp_tendsto hs
  simp only [Function.comp_def] at he
  exact he

omit [Nonempty ι] in
theorem Near.map (h : Near x y p m) (D : HolomorphicCoordinates A N ι)
    (hi : p ∈ U i) (hj : p ∈ U j) :
    Near (transport D i j x) (transport D i j y) p m := by
  unfold Near at h
  refine (((h.comp_tendsto (D.along hi hj)).trans
    ((D.bound hi hj).norm_left.pow (m+2))).const_smul_left (transition N i j p)).congr'
      ?_ EventuallyEq.rfl
  filter_upwards [continuousAt_fst.eventually (Overlap.eventual_transition N hi hj)] with q hq
  simp only [Pi.smul_apply,Function.comp_apply,transport,smul_sub,hq]

omit [Nonempty ι] in
theorem transport_comp (h : Coherent D) (hi : p ∈ U i) (hj : p ∈ U j) (hk : p ∈ U k)
    (x : PatchMap ι Y) (m : ℕ) :
    Near (transport D i j (transport D j k x)) (transport D i k x) p m := by
  refine IsBigO.of_bound 0 ?_
  have ht : Tendsto (D.base i j) (𝓝 (p,0)) (𝓝 p) :=
    continuousAt_fst.tendsto.comp (D.along hi hj)
  filter_upwards [h.comp i j k p hi hj hk,
    ht.eventually (Overlap.eventual_transition N hj hk),
    continuousAt_fst.eventually (Overlap.eventual_transition N hi hj),
    continuousAt_fst.eventually (Overlap.eventual_transition N hi hk)] with q he hjk hij hik
  have e : transport D i j (transport D j k x) q.1 q.2 = transport D i k x q.1 q.2 := by
    change transition N i j q.1 • transition N j k (D.base i j q) •
      x (change D j k (change D i j q)).1 (change D j k (change D i j q)).2 =
        transition N i k q.1 • x (change D i k q).1 (change D i k q).2
    rw [he,hjk,hij,hik,smul_smul,transition_mul h.closed i j k p hi hj hk]
  rw [e,sub_self,norm_zero,zero_mul]

omit [Nonempty ι] in
theorem near_iff (D : HolomorphicCoordinates A N ι) (hi : p ∈ U i) (hj : p ∈ U j) :
    Near (transport D i j y) x p m ↔
      (fun q : Y × (ι → ℂ) => transition N i j p • y (D.base i j q) (D.normal i j q)
        - x q.1 q.2) =O[𝓝 (p,0)] (fun q => ‖q.2‖ ^ (m+2)) := by
  have e : (fun q : Y × (ι → ℂ) => transport D i j y q.1 q.2 - x q.1 q.2) =ᶠ[𝓝 (p,0)]
      (fun q => transition N i j p • y (D.base i j q) (D.normal i j q) - x q.1 q.2) := by
    filter_upwards [continuousAt_fst.eventually (Overlap.eventual_transition N hi hj)] with q hq
    simp only [transport,hq]
  unfold Near
  exact ⟨fun h => h.congr' e EventuallyEq.rfl,fun h => h.congr' e.symm EventuallyEq.rfl⟩

end
end KT3.VectorJet
#print axioms KT3.VectorJet.Near.symm
#print axioms KT3.VectorJet.Near.trans
#print axioms KT3.VectorJet.Near.slice
#print axioms KT3.VectorJet.Near.map
#print axioms KT3.VectorJet.transport_comp
#print axioms KT3.VectorJet.near_iff
