import PrimitiveVanishing
import ANNS.ChapterIII.ManifoldIdentity

/-!
# The identity principle for forms in Lemma 4.3

Apply the scalar ANNS identity principle in local frames. A change of frame
preserves the common zero set, so the coefficients need only be available locally.
-/

namespace KT3.Primitive
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.Cartan.Boundary.Concavity
open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (A : Atlas X)

/-- A subset locally described in each frame by the simultaneous vanishing
of finitely many holomorphic coefficients. The frame size can vary with x. -/
def LocalZeroSet (S : Set X) : Prop :=
  ∀ x : X, ∃ (m : ℕ) (c : Fin m → X → ℂ), (∀ i, A.Good (c i) x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ ∀ i, c i y = 0

/-- Apply ANNS III.2.149 componentwise near a limit point of the zero germs. -/
theorem localZeroSet_identity {S : Set X} (hS : LocalZeroSet A S)
    (h : (interior S).Nonempty) : ∀ x, x ∈ S := by
  have hsub : (univ : Set X) ⊆ interior S := by
    apply isPreconnected_univ.subset_of_closure_inter_subset isOpen_interior
    · simpa only [univ_inter] using h
    rintro x ⟨hx, _⟩
    obtain ⟨m, c, hol, hrep⟩ := hS x
    have hc : ∀ᶠ y in 𝓝 x, ∀ i, c i y = 0 := by
      apply eventually_all.mpr
      intro i
      apply identity_near (hol i) (g := fun _ => 0) analyticAt_const
      apply mem_closure_iff_frequently.mpr
      refine ((mem_closure_iff_frequently.mp hx).and_eventually
        (eventually_eventually_nhds.mpr hrep)).mono ?_
      rintro y ⟨hy, he⟩
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp hy, he] with z hz hze
      exact (hze.mp hz) i
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hc, hrep] with y hy he
    exact he.mpr hy
  exact fun x => interior_subset (hsub (mem_univ x))

/-- Pointwise realization of a space of global forms with holomorphic
coefficients in local frames. Only one adapted chart is required to start
the continuation. -/
theorem identity_of_frames {B J E : Type} [Zero B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : Charts J E) (localForm : B → J → E → E →L[ℂ] ℂ)
    {F : X → Type} [∀ x, Zero (F x)] (value : B → ∀ x, F x)
    (faithful : ∀ v, (∀ x, value v x = 0) → v = 0)
    (frames : ∀ v, LocalZeroSet A {x | value v x = 0})
    (x₀ : X) (j : J) (z : X → E) (hz : ContinuousAt z x₀) (hy : z x₀ ∈ C.Y j)
    (read : ∀ v, ∀ᶠ x in 𝓝 x₀, localForm v j (z x) = 0 → value v x = 0) :
    ∀ v, (∀ i p, p ∈ C.Y i → localForm v i =ᶠ[𝓝 p] 0) → v = 0 := by
  intro v hv
  apply faithful v
  apply localZeroSet_identity A (frames v)
  refine ⟨x₀, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hz.tendsto.eventually (hv j _ hy), read v] with x hx he
  exact he hx

end KT3.Primitive

#print axioms KT3.Primitive.localZeroSet_identity
#print axioms KT3.Primitive.identity_of_frames