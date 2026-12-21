import SliceConvergence

/-! # Exact normalized coordinates and their inverse Taylor family -/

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
variable (P : Cover D n U) {u : J → X → H r}

/-- Exact ambient gluing gives all finite orders for the very same system. -/
theorem linear_type (hu : P.FixedFrame u)
    (he : ∀ j k p, p ∈ U j → p ∈ U k → ∀ᶠ x in 𝓝 (i.val.base p),
      u j x = transition P.N j k p • u k x) (m : ℕ) :
    OfType A P.changes.coordinates m (P.toLocal u) := by
  refine ⟨fun j => (P.chart j).localize_tangent (P.fixed_iff.mp hu j),?_⟩
  intro j k p hj hk
  apply IsBigO.of_bound 0
  filter_upwards [((P.chart j).from_tendsto hj).eventually (he j k p hj hk),
    ((P.chart j).from_tendsto hj).eventually ((P.chart k).from_to hk)] with z hz ht
  change ‖transition P.N j k p • u k ((P.chart k).fromProd
    ((P.chart k).toProd ((P.chart j).fromProd z))) - u j ((P.chart j).fromProd z)‖ ≤ _
  rw [ht,hz,sub_self,norm_zero,zero_mul]

variable [NeZero r]

/-- The Taylor coefficients come from a single actual local inverse
of the normalized defining functions. -/
theorem linear_inverse (hu : P.FixedFrame u)
    (he : ∀ j k p, p ∈ U j → p ∈ U k → ∀ᶠ x in 𝓝 (i.val.base p),
      u j x = transition P.N j k p • u k x) :
    ∃ (a : System J (Fin r) Y) (F : Coefficients U (Fin r)),
      Inverse A U (P.toLocal u) a ∧ Formal A P.changes.coordinates F ∧
      ∀ j p, p ∈ U j → ∀ d, blocks F j p d = coeffAt (a j) p d := by
  have ht := P.linear_type hu he
  obtain ⟨a,ha⟩ := inverse_system (ht 0).tangent
  let F : Coefficients U (Fin r) := fun d s => coeffAt (a s.1) s.2.val d
  have e (j : J) (p : Y) (hj : p ∈ U j) (d : ℕ) :
      blocks F j p d = coeffAt (a j) p d := by
    rw [blocks,JetEquations.value,dite_eq_left hj]
  have hf : Holomorphic A F := by
    intro j p hj d l
    apply (coeff_good (ha j).1 hj d l).congr
    exact ((U j).isOpen.eventually_mem hj).mono fun y hy => congrFun (e j y hy d).symm l
  refine ⟨a,F,ha,⟨hf,?_⟩,e⟩
  intro m
  obtain ⟨v,hv⟩ := inverse_system (trunc_tangent hf m)
  have tv := fun j => (hv j).1
  refine ⟨v,(ht m).transfer tv ?_,hv⟩
  intro j p hj
  refine close_near ((ht m).tangent j) (tv j) (fun y hy => ?_) hj
  refine inverse_contact (fun k => (ha k).1) (trunc_tangent hf m)
    (ha.swap (ht m).tangent) hv hy ?_
  unfold truncated
  rw [show blocks F j y = coeffAt (a j) y from funext (e j y hy)]
  exact coeff_fixed (ha j).1 hy m

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.linear_type
#print axioms KT3.CI.Cover.linear_inverse
