import CISelection
import CIAtlasChanges
import Lemma24Ideal

/-! # Independence under arbitrary refinement with its assigned charts -/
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
variable (P : Cover D n U) (f : K → J) (sub : ∀ a, V a ≤ U (f a))

def refine : Cover D n V where
  g a := P.g (f a)
  sub a p hp := P.sub _ p (sub a hp)
  chart a :=
    { c := (P.chart (f a)).c
      d := (P.chart (f a)).d
      split := (P.chart (f a)).split
      ambient := (P.chart (f a)).ambient
      axis := (P.chart (f a)).axis
      trace := fun p h => (P.chart (f a)).trace p (sub a h) }
  normal a p h := P.normal _ p (sub a h)

theorem subatlas : Subatlas (P.refine f sub).changes P.changes f where
  sub := sub
  scalar a b p ha hb := by
    rw [(P.refine f sub).read ha hb,P.read (sub a ha) (sub b hb)]
    rfl
  coord _ _ _ _ _ := EventuallyEq.rfl

theorem type_refine_iff [NeZero r] (cov : iSup U = ⊤) (cv : iSup V = ⊤) (m : ℕ) :
    (∃ u, IdealType A (P.refine f sub).changes.coordinates m u) ↔
      ∃ v, IdealType A P.changes.coordinates m v :=
  (P.subatlas f sub).type_iff (P.coherent cov) cv m

theorem infinite_refine_iff [NeZero r] (cov : iSup U = ⊤) (cv : iSup V = ⊤) :
    IdealInfinite A (P.refine f sub).changes.coordinates ↔ IdealInfinite A P.changes.coordinates :=
  (P.subatlas f sub).infinite_iff (P.coherent cov) cv

variable {W : J → Opens Y} (small : ∀ j, closure (W j : Set Y) ⊆ (U j : Set Y))
open KT3.SerreRestriction.StepTwo.ProductCover

abbrev shrink := P.refine id (base_sub small)

/-- Restriction preserves the actual inverse equations for every truncation. -/
theorem restrict_formal {F : Coefficients U (Fin r)}
    (h : Formal A P.changes.coordinates F) :
    Formal A (P.shrink small).changes.coordinates (JetEquations.restrict (base_sub small) F) := by
  have h₁ := h.restrictTo small
  refine ⟨h₁.hol,?_⟩
  intro m
  obtain ⟨u,hu,hi⟩ := h₁.stage m
  refine ⟨u,⟨hu.tangent,?_⟩,hi⟩
  intro j k p hj hk
  have he := hu.glue j k p hj hk
  refine he.congr' ?_ EventuallyEq.rfl
  filter_upwards with q
  rw [VectorJet.defect,VectorJet.defect,shrink_transition small P.N hj hk,
    (P.subatlas id (base_sub small)).scalar j k p hj hk]
  rfl

end Cover

namespace Selection
variable {T : Opens X} [T2Space Y] (S : Selection D n T)

abbrev main := S.atlas.shrink S.small

theorem infinite_iff [NeZero r] :
    IdealInfinite A S.main.changes.coordinates ↔ IdealInfinite A S.atlas.changes.coordinates :=
  S.atlas.infinite_refine_iff id (SerreRestriction.StepTwo.ProductCover.base_sub S.small)
    S.outer_cov S.middle_cov

end Selection

end
end KT3.CI
#print axioms KT3.CI.Cover.subatlas
#print axioms KT3.CI.Cover.type_refine_iff
#print axioms KT3.CI.Cover.infinite_refine_iff
#print axioms KT3.CI.Cover.restrict_formal
#print axioms KT3.CI.Selection.infinite_iff
