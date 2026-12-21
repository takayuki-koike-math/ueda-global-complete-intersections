import ANNS.ChapterIII.BundleTransport
import Mathlib.Algebra.Exact.Basic

/-! # Holomorphic quotient bundles from a fiberwise exact sequence

Given a fiberwise exact pair whose second arrow is holomorphic and
surjective, transport its target bundle to the algebraic quotient fibers.
The canonical projection is holomorphic and the quotient is isomorphic
to the original target by an isomorphism commuting with projection. -/
namespace KT3.HolomorphicQuotient
open Function
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.ComplexTangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {k m n : ℕ}
    (E : HolBundle.Object A k) (F : HolBundle.Object A m) (G : HolBundle.Object A n)
    (i : ∀ x, E.V x →ₗ[ℂ] F.V x) (d : ∀ x, F.V x →ₗ[ℂ] G.V x)
    (he : ∀ x, LinearMap.range (i x) = LinearMap.ker (d x))
    (hs : ∀ x, Surjective (d x))

abbrev fiber (x : X) := F.V x ⧸ LinearMap.range (i x)
abbrev projection (x : X) : F.V x →ₗ[ℂ] fiber E F i x := (LinearMap.range (i x)).mkQ

def identify (x : X) : fiber E F i x ≃ₗ[ℂ] G.V x :=
  (Submodule.quotEquivOfEq _ _ (he x)).trans
    ((d x).quotKerEquivOfSurjective (hs x))

theorem identify_projection (x : X) (v : F.V x) :
    identify E F G i d he hs x (projection E F i x v) = d x v := rfl

def quotient : HolBundle.Object A n :=
  (G.data.transport (identify E F G i d he hs)).object

def iso : (quotient E F G i d he hs).data.Iso G.data :=
  G.data.transportIso (identify E F G i d he hs)

theorem holomorphic (hd : F.data.IsMap G.data d) :
    F.data.IsMap (quotient E F G i d he hs).data (projection E F i) := by
  apply (F.data.map_iff (quotient E F G i d he hs).data).mpr
  apply ANNS.ChapterII.Ringed.BundleSections.compatible_of_good
  intro v x hv
  apply (G.data.transport_good (identify E F G i d he hs)).mpr
  exact (hd ⟨x,v x⟩).comp (F := fun z => (⟨z,v z⟩ : Bundle.TotalSpace (H m) F.V)) hv

theorem exact_projection (x : X) :
    Function.Exact (i x) (projection E F i x) ∧ Surjective (projection E F i x) := by
  refine ⟨?_,Submodule.mkQ_surjective _⟩
  intro v
  exact Submodule.Quotient.mk_eq_zero _

end
end KT3.HolomorphicQuotient
#print axioms KT3.HolomorphicQuotient.identify_projection
#print axioms KT3.HolomorphicQuotient.iso
#print axioms KT3.HolomorphicQuotient.holomorphic
#print axioms KT3.HolomorphicQuotient.exact_projection
