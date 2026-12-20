import IdealRank
import ANNS.ChapterIII.FormOverlap
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Extend equality of bundle-valued Dolbeault forms from a dense subset

The exterior algebra is only used as a vector space. Its algebraic dual
separates points, and each coordinate of a smooth form is continuous.
-/

open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Topology ContDiff Classical

namespace KT3

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 5400

namespace IdealSequence
open AnalyticGeometry Dimension

/-- The local dimension of the image is strictly smaller than that of X.
This proof needs neither connectedness nor a metric. -/
theorem dense_outside {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {B : Atlas Y} {i : B.object ⟶ A.object}
    (hi : ClosedEmbedding.Presentation i)
    (hd : ∀ y : Y, B.dim y < A.dim (i.val.base y)) :
    Dense (Set.range i.val.base)ᶜ := by
  intro x
  by_contra hx
  have h : ∀ᶠ z in 𝓝 x, z ∈ Set.range i.val.base := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with z hz
    exact by_contra fun hn => hz (subset_closure hn)
  obtain ⟨y,rfl⟩ := h.self_of_nhds
  have hg : setGerm A.object (i.val.base y) (Set.range i.val.base) = ⊤ := by
    apply top_unique
    exact (Branches.set_le (A := univ)).mpr (h.mono fun _ hz _ => hz)
  have he := image_germ_dimension hi y
  rw [hg,germ_top_dim (example_2_31_i A.manifold), smooth (A.modeledAt _)] at he
  exact (hd y).ne (Nat.cast_injective he).symm

theorem dense_outside_pure {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {B : Atlas Y} {i : B.object ⟶ A.object}
    (hi : ClosedEmbedding.Presentation i) {d : ℕ} (bx : A.Pure (d+1)) (by' : B.Pure d) :
    Dense (Set.range i.val.base)ᶜ :=
  dense_outside hi fun y => by rw [bx _, by' _]; exact Nat.lt_succ_self _

end IdealSequence

namespace DenseForm

open Bidegree Bidegree.WithFrame Bundle
open scoped Bundle

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r p q : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H r) V)]
    {P : HolBundle.Presentation A V r} {U : Opens X} {x : X}

theorem continuous_coordinate (v : P.Form U p q) (a : P.Display)
    (ha : x ∈ a.base) (hu : x ∈ U) (i : Fin r) (d : Alg a.dim →ₗ[ℂ] ℂ) :
    ContinuousAt (fun z => d (v.point a z i)) x := by
  let b := a.cut U
  have hb : x ∈ b.base := ⟨ha,hu⟩
  exact ((smooth_coordinate (v.val ⟨b,a.cut_in U⟩ i) d).continuousOn.continuousAt
    (b.domain.isOpen.mem_nhds (b.to_domain hb))).comp (b.e.continuousAt (b.source hb))

/-- Equality of the columns in a single frame at each point of the dense
set suffices. The chosen frame may vary from one point to the next. -/
theorem ext {S : Set X} (hS : Dense S) {v w : P.Form U p q}
    (h : ∀ x ∈ S, x ∈ U → ∃ a : P.Display, x ∈ a.base ∧
      ∀ i, v.point a x i = w.point a x i) : v = w := by
  apply Form.point_ext
  intro a x ha hu i
  have := mem_closure_iff_nhdsWithin_neBot.mp (hS x)
  have he (d : Alg a.dim →ₗ[ℂ] ℂ) : d (v.point a x i) = d (w.point a x i) := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((continuous_coordinate v a ha hu i d).tendsto.mono_left (show 𝓝[S] x ≤ 𝓝 x from nhdsWithin_le_nhds))
      ((continuous_coordinate w a ha hu i d).tendsto.mono_left (show 𝓝[S] x ≤ 𝓝 x from nhdsWithin_le_nhds)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (a.base.isOpen.mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hu)] with z hz hza hzu
    obtain ⟨b,hb,hb'⟩ := h z hz hzu
    apply congrArg d
    rw [Form.point_change v a b hza hb hzu, Form.point_change w a b hza hb hzu]
    exact Finset.sum_congr rfl fun j _ => by rw [hb' j]
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  exact hd (by rw [map_sub,he d,sub_self])

end DenseForm
end KT3

#print axioms KT3.IdealSequence.dense_outside
#print axioms KT3.IdealSequence.dense_outside_pure
#print axioms KT3.DenseForm.continuous_coordinate
#print axioms KT3.DenseForm.ext
