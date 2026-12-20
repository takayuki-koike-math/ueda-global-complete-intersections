import ANNS.ChapterIII.PicardRealEquivalence
import ANNS.ChapterIII.SerreSheafFormula
import Mathlib.LinearAlgebra.Dual.Lemmas
import ResiduePairing

/-! # The two Serre pairings for the structure sheaf in Lemma 4.4. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison

attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Picard HolBundle HolBundle.Presentation Serre
open Bundle
open ANNS.NonnegativeCohomology

namespace KT3.StructureDual
noncomputable section
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {n l : ℕ} {b : A.Pure n}

abbrev trivial (A : Atlas X) : Coefficients A := SheafOfModules.unit (structureSheaf A.object)

def line (A : Atlas X) : HolBundle.Object A 1 where
  V := Trivial X (ANNS.ChapterIII.ComplexTangent.H 1)
  data := ProductBundle.bundle A 1

def iso (A : Atlas X) : trivial A ≅ (line A).sheaf := (ProductBundle.lineIso A).symm

abbrev H1 (A : Atlas X) := Hs (O A.object) 1

abbrev canonical (b : A.Pure n) := twist b (trivial A)

def compare (A : Atlas X) : Group A (trivial A) 1 ≃ₗ[ℂ] H1 A :=
  CartanSerre.linearComparison (trivial A) A.object.scalar 1

variable (g : Fundamental.Metric b) (h : 1 + l = n)

def form : H1 A ≃ₗ[ℂ] Module.Dual ℂ (Group A (canonical b) l) := by
  have := (finite_pair b (iso A) 1 l).2
  exact ((compare A).symm.trans (induced (iso A) g h).toLinearEquiv).trans
    LinearMap.toContinuousLinearMap.symm

def pairing : Group A (canonical b) l →ₗ[ℂ] Module.Dual ℂ (H1 A) :=
  (form g h).toLinearMap.flip

theorem nondeg : (pairing g h).Nondegenerate := by
  constructor
  · intro y he
    by_contra hy
    obtain ⟨u,hu⟩ := Module.Projective.exists_dual_ne_zero ℂ hy
    obtain ⟨x,rfl⟩ := (form g h).surjective u
    exact hu (he x)
  · intro x he
    apply (form g h).injective
    rw [map_zero]
    exact LinearMap.ext (fun y => he y)

end
end KT3.StructureDual
#print axioms KT3.StructureDual.nondeg
