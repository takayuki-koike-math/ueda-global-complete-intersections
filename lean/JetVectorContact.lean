import JetVectorType
import JetVectorExpand
import JetVectorInverse
import JetVectorClose

/-! # Comparing inverses at the same order -/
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

variable {B : Coordinates N ι} {u v a b : System J ι Y}
    {V : Opens Y} {x y : PatchMap ι Y}


theorem close_coeff (hx : Tangent A V x) (hy : Tangent A V y) (hp : p ∈ V)
    (h : Close (x p) (y p) m) :
    ∀ d, d < m → coeffAt x p d = coeffAt y p d := by
  apply part_unique
  intro r hr
  exact (coeff_fixed hx hp r).symm.trans ((h.lower hr).trans (coeff_fixed hy hp r))

omit [Nonempty ι] in
theorem coeff_close (hx : Tangent A V x) (hy : Tangent A V y) (hp : p ∈ V)
    (h : ∀ d, d < m → coeffAt x p d = coeffAt y p d) :
    Close (x p) (y p) m := by
  have he := coeff_fixed hx hp m
  rw [part_congr h] at he
  exact he.trans (coeff_fixed hy hp m).symm

theorem close_near (hx : Tangent A V x) (hy : Tangent A V y)
    (he : ∀ p, p ∈ V → Close (x p) (y p) m) (hp : p ∈ V) :
    Near x y p m := by
  refine ((coeff_expansion hx hp m).sub (coeff_expansion hy hp m)).congr' ?_ EventuallyEq.rfl
  filter_upwards [continuousAt_fst.eventually (V.isOpen.eventually_mem hp)] with q hq
  rw [part_congr (close_coeff hx hy hq (he _ hq)),sub_sub_sub_cancel_right]

omit [Nonempty ι] in
theorem tangent_limit (hx : Tangent A V x) (hp : p ∈ V) :
    Tendsto (x p) (𝓝 0) (𝓝 0) := by
  simpa only [(hx p hp).2.1] using (hx p hp).2.2.continuousAt.tendsto

omit [Nonempty ι] in
theorem inverse_contact (hu : ∀ j, Tangent A (U j) (u j)) (hv : ∀ j, Tangent A (U j) (v j))
    (ha : Inverse A U u a) (hb : Inverse A U v b) (hj : p ∈ U j)
    (h : Close (u j p) (v j p) m) : Close (a j p) (b j p) m :=
  h.inverse (tangent_slice (ha j).1 hj) (tangent_slice (hb j).1 hj)
    ((hb j).1 p hj).2.1 (tangent_limit (hu j) hj) (tangent_limit (hv j) hj)
    (((ha j).2 p hj).mono fun _ he => he.2) (((hb j).2 p hj).mono fun _ he => he.1)

omit [Nonempty ι] in
theorem inverse_system (hu : ∀ j, Tangent A (U j) (u j)) :
    ∃ a, Inverse A U u a := by
  choose a ha using fun j => inverse_patch (hu j)
  exact ⟨a,ha⟩

end
end KT3.VectorJet
#print axioms KT3.VectorJet.close_coeff
#print axioms KT3.VectorJet.coeff_close
#print axioms KT3.VectorJet.close_near
#print axioms KT3.VectorJet.inverse_contact
#print axioms KT3.VectorJet.inverse_system
