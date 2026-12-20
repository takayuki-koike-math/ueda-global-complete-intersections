import ANNS.ChapterIII.SurfaceHodgeNumbers
import ANNS.ChapterIII.PicardRealEquivalence
import ANNS.ChapterIII.DolbeaultHodgeSymmetry
import StructureDual

/-! # The space of holomorphic one-forms with its L² metric, and Hodge conjugation. -/
open CategoryTheory TopologicalSpace
open scoped Classical InnerProductSpace
open ANNS.ChapterII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault Hodge
open AnalyticGeometry.Picard.Torus (dol)
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.KahlerOne
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {A : Atlas X} {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)

abbrev HolOne (b : A.Pure n) := (Tangent.cotangent b).data.HolSections ⊤
abbrev Forms (A : Atlas X) := ProductBundle.bundle A 1
abbrev metric (A : Atlas X) := (IsUnitaryFlat.trivial A 1).metric

/-- Hodge conjugation is taken on the actual holomorphic cotangent sections. -/
def conjugate : HolOne b ≃ₗ⋆[ℂ] StructureDual.H1 A :=
  ((DeRham.oneFormSections b).symm.trans (DeRham.scalarSymmetry g hg 1 0)).trans (dol b)


def toTest : harmonic g (metric A) 1 0 →ₗ[ℂ] TestMetric g (metric A) 1 0 :=
  ((compactTests (Forms A) 1 0).trans (toMetric g (metric A) 1 0)).toLinearMap.comp
    (harmonic g (metric A) 1 0).subtype

omit [T2Space X] in
theorem injective : Function.Injective (toTest g) :=
  ((compactTests (Forms A) 1 0).trans (toMetric g (metric A) 1 0)).injective.comp
    (Submodule.subtype_injective _)

/-- The inner product is inherited directly from ANNS's integral on test
forms. Compactness makes every global smooth form a test form. -/
abbrev Space := LinearMap.range (toTest g)

def metricIso : Space g ≃ₗ[ℂ] Dol (Forms A) 1 0 :=
  (LinearEquiv.ofInjective (toTest g) (injective g)).symm.trans
    (harmonicIso g (metric A) 1 0)

def holomorphic : Space g ≃ₗ[ℂ] HolOne b :=
  (metricIso g).trans (DeRham.oneFormSections b)

def hodge : Space g ≃ₗ⋆[ℂ] StructureDual.H1 A :=
  (holomorphic g).trans (conjugate g hg)

theorem finite : FiniteDimensional ℂ (Space g) := by
  have := DeRham.finite_piece g (metric A) 1 0
  exact Module.Finite.of_surjective (metricIso g).symm.toLinearMap (metricIso g).symm.surjective

theorem l2_formula [MeasurableSpace X] [BorelSpace X] (u v : harmonic g (metric A) 1 0) :
    ⟪toTest g u,toTest g v⟫_ℂ =
      l2 g (metric A) ((Forms A).asMixed ⊤ 1 0 v.val) ((Forms A).asMixed ⊤ 1 0 u.val) := rfl

end
end KT3.KahlerOne
#print axioms KT3.KahlerOne.conjugate
#print axioms KT3.KahlerOne.holomorphic
#print axioms KT3.KahlerOne.hodge
#print axioms KT3.KahlerOne.finite
#print axioms KT3.KahlerOne.l2_formula
