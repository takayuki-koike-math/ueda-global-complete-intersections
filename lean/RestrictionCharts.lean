import AdaptedPrimitives
import FormIdentity
import Proposition41

/-! # Restriction on one-forms in Lemma 4.3. -/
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



namespace KT3.LaurentFamily
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open KT3.Primitive
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Y : TopCat.{0}} [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : ComplexGeometry.Atlas Y}
  (F : LaurentFamily A U Q)
  {G : Type} [AddCommGroup G]
  {B : Type} [AddCommGroup B]
  {X : TopCat.{0}} [PreconnectedSpace X] {AX : Atlas X} {d : ℕ}

/-- Local formulas for a family of global holomorphic one-forms and their
pullback to the hypersurface. No primitive or analytic continuation is
supplied. The local differential symmetry is the coordinate closedness
of the forms on X. -/
structure FormCharts (AX : Atlas X) (res : B →+ H) (C : Primitive.Charts J (ComplexTangent.H (d+1))) where
  coord : Coordinates C A U F.normal
  axis : ∀ j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
    C.w j z = Slice.last d 1 z 0 ∧ (Slice.last d 1 z = 0 → z ∈ C.Y j)
  coeff : B → J → ComplexTangent.H (d+1) → ComplexTangent.H (d+1) →L[ℂ] ℂ
  closed : ∀ v j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p, ClosedAt (coeff v j) z
  changes : ∀ v, FormChanges C (coeff v)
  read : J → ComplexTangent.H (d+1) → H →ₗ[ℂ] ComplexTangent.H d →L[ℂ] ℂ
  pullback : ∀ v j p, p ∈ C.Y j → ∀ u : ComplexTangent.H d,
    coeff v j p ((Slice.blocks d 1).symm (u, 0)) = read j p (res v) u
  fiber : X → Type
  [zero : ∀ x, Zero (fiber x)]
  value : B → ∀ x, fiber x
  faithful : ∀ v, (∀ x, value v x = 0) → v = 0
  frames : ∀ v, LocalZeroSet AX {x | value v x = 0}
  x₀ : X
  j₀ : J
  chart : X → ComplexTangent.H (d+1)
  continuous : ContinuousAt chart x₀
  center : chart x₀ ∈ C.Y j₀
  evaluate : ∀ v, ∀ᶠ x in 𝓝 x₀, coeff v j₀ (chart x) = 0 → value v x = 0

theorem oneForms_injective
    (restrict : G →+ Cech.Class Y Torus)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {res : B →+ H} {C : Primitive.Charts J (ComplexTangent.H (d+1))}
    (a : F.FormCharts AX res C) : Function.Injective res := by
  let := a.zero
  have ns := no_sections_of_coordinates C a.coord F.cover F.closedN restrict noExt
  exact restriction_injective C (divide_adapted C a.axis) ns res a.coeff
    (primitives_of_restriction C a.axis res a.coeff a.closed a.changes a.read a.pullback)
    (identity_of_frames AX C a.coeff a.value a.faithful a.frames
      a.x₀ a.j₀ a.chart a.continuous a.center a.evaluate)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.oneForms_injective
