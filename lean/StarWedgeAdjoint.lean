import StarWedgePair
import StarWedgeRight
import ANNS.ChapterIII.StarHodgeTransfer

/-! # The smooth L² adjoint of a scalar wedge in any bidegree -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge ComplexTangent
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.StarWedge
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r p q : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
    {P : Presentation A V r} {b : A.Pure n} (g : Fundamental.Metric b)
    {U : Opens X}

/-- The inverse star on a prescribed homogeneous component. -/
theorem unstar_form (v : P.MixedForm U) (hv : P.ofDegree (n-q) (n-p) v.val) (hp : p ≤ n) (hq : q ≤ n) :
    ∃ x : P.Form U p q, starE g P U (P.asMixed U p q x) = v := by
  have hs := star_type g (v := v) hv
  rw [Nat.sub_sub_self hp,Nat.sub_sub_self hq] at hs
  have ht : P.ofDegree p q (unstarE g P U v).val := by
    rw [unstar_homogeneous g hv]
    exact fun a ha i => Submodule.smul_mem _ _ (hs a ha i)
  exact ⟨⟨_,(unstarE g P U v).property,ht⟩,inverse_right g v⟩

private theorem base_ext {u v : P.BaseForm U} (e : ∀ j, u.val j = v.val j) : u = v := by
  cases u
  cases v
  congr 1
  exact funext e

/-- Right multiplication by the conjugate in the starred slot. This
order avoids any commutation factor depending on degree. -/
theorem move_wedge (h : P.Metric) (α : P.BaseForm U) (v w t : P.MixedForm U)
    (ht : ∀ j i, t.val j i = v.val j i * cbar j.val.domain (α.val j)) :
    h.pair v (α.wedge w) = h.pair t w := by
  apply base_ext
  intro j
  rw [h.pair_formula,h.pair_formula]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [ht]
  change _ * cbar j.val.domain (α.val j * w.val j k) = _
  rw [map_mul]
  simp only [mul_assoc]


/-- The adjoint of left multiplication by a scalar (0,1)-form is
inverse star after right multiplication of the starred form by its
conjugate. No flatness or differential condition on the scalar is needed. -/
theorem exists_adjoint [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (h : P.Metric) (α : P.BaseForm ⊤) (hα : ∀ j, α.val j ∈ degree j.val.domain 0 1)
    (y : P.Form ⊤ p (q+1)) (hp : p ≤ n) (hq : q+1 ≤ n) :
    ∃ x : P.Form ⊤ p q, ∀ u : P.Form ⊤ p q,
      l2 g h (P.asMixed ⊤ p (q+1) y) (α.wedge (P.asMixed ⊤ p q u)) =
      l2 g h (P.asMixed ⊤ p q x) (P.asMixed ⊤ p q u) := by
  let z := P.asMixed ⊤ p (q+1) y
  let v := starE g P ⊤ z
  have hv : P.ofDegree (n-(q+1)) (n-p) v.val := star_type g (v := z) y.property.2
  have ht := right_degree α v hα hv
  rw [show n-(q+1)+1 = n-q by omega] at ht
  obtain ⟨x,hx⟩ := unstar_form g _ ht hp (show q ≤ n by omega)
  refine ⟨x,fun u => l2_of_eq g h _ _ _ _ ?_⟩
  rw [hx]
  exact move_wedge h α v _ (right α v) (right_val α v)

end
end ANNS.ChapterIII.StarWedge
#print axioms ANNS.ChapterIII.StarWedge.unstar_form
#print axioms ANNS.ChapterIII.StarWedge.move_wedge
#print axioms ANNS.ChapterIII.StarWedge.exists_adjoint
