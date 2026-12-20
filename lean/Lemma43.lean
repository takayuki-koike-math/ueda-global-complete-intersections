import IdealDuality
import RestrictionCharts
import StructureDual

/-! # Lemma 4.3 from charts, the Hodge square and the direct image comparison. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
namespace KT3.LaurentFamily
noncomputable section
variable {H B G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup G] {V : Submodule ℂ H}
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {d : ℕ} {bx : AX.Pure (d+1)} {i : A.object ⟶ AX.object}

/-- The map c is the comparison from the cohomology of the direct image.
Only its compatibility with restriction is needed in degree one. -/
theorem lemma43
    (restrict : G →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (r : HodgeRestriction B H (H1 AX) (H1 A) V)
    {C : Primitive.Charts J (ComplexTangent.H (d+1))}
    (a : F.FormCharts AX r.forms.toAddMonoidHom C)
    (hi : ClosedEmbedding.Presentation i) (hy : A.Pure d) (g : Fundamental.Metric bx)
    (c : Hs (IdealSequence.direct i) 1 → H1 A)
    (hc : ∀ x, c (Sheaf.H.map (restriction i) 1 x) = r.classes x) :
    Function.Injective r.forms ∧ Function.Injective r.classes ∧
      Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1) ∧
      Subsingleton (Serre.Group AX (pole i bx) d) := by
  have h : Function.Injective r.forms := F.oneForms_injective restrict noExt a
  have h' := r.classes_injective h
  refine ⟨h,h',vanishings i hi hy g ?_⟩
  intro x y hxy
  exact h' ((hc x).symm.trans ((congrArg c hxy).trans (hc y)))

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.lemma43
