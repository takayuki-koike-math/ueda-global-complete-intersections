import LinearScalarInverse
import LinearScalarRegular
import LinearScalarTerms

/-! # From exact normalized hypersurface coordinates to the scalar input in Section 3 -/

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



open KT3.JetEquations

theorem scalar_term (F : Coefficients U (Fin 1)) (j : J) (p : Y) (d : ℕ) (t : ℂ) :
    Term (blocks F j p d) (fun _ => t) 0 = scalarEntry F j p d * t^(d+2) := by
  have hk : (fun _ : Fin 1 => d+2) ∈ indices (Fin 1) (d+2) := by
    rw [scalar_indices]
    exact Finset.mem_singleton_self _
  rw [Term,homogeneous,block,scalar_indices,Finset.sum_singleton,mono,Fintype.prod_unique,
    coeff,dite_eq_left hk]
  rfl

theorem scalar_sums {F : Coefficients U (Fin 1)} {a : PatchMap (Fin 1) Y}
    (h : Tangent A (U j) a)
    (he : ∀ p, p ∈ U j → ∀ d, blocks F j p d = coeffAt a p d)
    {K : Set Y} (hk : K ⊆ (U j : Set Y)) :
    GermSums K (nonlinearPart a) (scalarEntry F j) := by
  refine ⟨fun p hp => nonlinear_regular (h p (hk hp)).1,?_⟩
  intro p hp
  have ht : Tendsto (fun t : ℂ => fun _ : Fin 1 => t) (𝓝 0) (𝓝 0) :=
    (continuous_pi fun _ => continuous_id).tendsto 0
  filter_upwards [ht.eventually (sums_terms h (hk hp) 0)] with t ht'
  refine ht'.congr_fun fun d => ?_
  rw [← he p (hk hp) d]
  exact (scalar_term F j p d t).symm

namespace Cover

variable {D : LineAtlas i 1} [CompactSpace Y] [ConnectedSpace Y]
    (P : Cover D n U)

/-- The very same fiber inverse supplies both the finite equations
and the convergent nonlinear tail. No uniform radius is assumed. -/
theorem scalar_input (hi : ClosedEmbedding.Presentation i) (cov : iSup U = ⊤)
    (nt : NonTorsion i D.inv) {u : J → X → H 1} (hu : P.FixedFrame u)
    (he : ∀ j k p, p ∈ U j → p ∈ U k → ∀ᶠ x in 𝓝 (i.val.base p),
      u j x = transition P.N j k p • u k x)
    {V : J → Opens Y} (hv : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y)) :
    ∃ G, P.Equations G ∧ ∀ j, ∃ g, GermSums (closure (V j : Set Y)) g (scalarEntry G j) := by
  obtain ⟨a,G,ha,hf,hc⟩ := P.linear_inverse hu he
  refine ⟨G,(P.equations_iff hi cov nt).mpr hf,?_⟩
  intro j
  exact ⟨nonlinearPart (a j),scalar_sums (ha j).1 (hc j) (hv j)⟩

end Cover

end
end KT3.CI
#print axioms KT3.CI.scalar_term
#print axioms KT3.CI.scalar_sums
#print axioms KT3.CI.Cover.scalar_input
