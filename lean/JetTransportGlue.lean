import JetTransportCompose

/-! # Holomorphic descent for normalized finite jets -/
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


omit [Nonempty ι] in
theorem Tangent.mono (h : Tangent A W x) (h' : Z ≤ W) : Tangent A Z x :=
  fun p hp => h p (h' hp)

theorem agree_terms (hx : Tangent A W x) (hy : Tangent A Z y) (hw : p ∈ W) (hz : p ∈ Z)
    (h : Near x y p m) : ∀ d, d < m → coeffAt x p d = coeffAt y p d :=
  close_coeff (hx.mono (show W ⊓ Z ≤ W from inf_le_left)) (hy.mono inf_le_right)
    (show p ∈ W ⊓ Z from ⟨hw,hz⟩) h.slice

/-- Make one holomorphic representative on W by retaining just the prescribed
Taylor terms on each patch. No common radius is required for the input germs. -/
theorem glue_jet (cov : iSup V = ⊤) (u : K → PatchMap ι Y)
    (hu : ∀ a, Tangent A (W ⊓ V a) (u a))
    (he : ∀ a b p, p ∈ W → p ∈ V a → p ∈ V b → Near (u a) (u b) p m) :
    ∃ v, Tangent A W v ∧ ∀ a p, p ∈ W → p ∈ V a → Near (u a) v p m := by
  have hex (p : Y) : ∃ a, p ∈ V a :=
    Opens.mem_iSup.mp (by rw [cov]; trivial)
  choose idx hi using hex
  let B : Y → Blocks ι := fun p d => if d < m then coeffAt (u (idx p)) p d else 0
  have eq (a : K) (p : Y) (hw : p ∈ W) (ha : p ∈ V a) (d : ℕ) (hd : d < m) :
      B p d = coeffAt (u a) p d := by
    rw [show B p d = coeffAt (u (idx p)) p d from ite_eq_left hd]
    exact agree_terms (hu _) (hu _) ⟨hw,hi p⟩ ⟨hw,ha⟩ (he _ _ p hw (hi p) ha) d hd
  refine ⟨fun p => part (B p) m,part_tangent m ?_,?_⟩
  · intro p hp d l
    by_cases hd : d < m
    · apply (coeff_good (hu (idx p)) (show p ∈ W ⊓ V (idx p) from ⟨hp,hi p⟩) d l).congr
      filter_upwards [W.isOpen.eventually_mem hp,(V (idx p)).isOpen.eventually_mem (hi p)]
        with z hw ha
      exact congrFun (eq _ z hw ha d hd).symm l
    · simp only [B,ite_eq_right hd,Pi.zero_apply]
      exact analyticAt_const
  · intro a p hw ha
    refine (coeff_expansion (hu a) (show p ∈ W ⊓ V a from ⟨hw,ha⟩) m).congr' ?_ EventuallyEq.rfl
    filter_upwards [continuousAt_fst.eventually (W.isOpen.eventually_mem hw),
      continuousAt_fst.eventually ((V a).isOpen.eventually_mem ha)] with q hw' ha'
    rw [part_congr (eq a q.1 hw' ha')]

end
end KT3.VectorJet
#print axioms KT3.VectorJet.Tangent.mono
#print axioms KT3.VectorJet.agree_terms
#print axioms KT3.VectorJet.glue_jet
