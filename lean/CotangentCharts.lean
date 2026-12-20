import RestrictionCharts
import HolSectionIdentity
import KahlerRestriction

/-! # Actual global cotangent sections in the adapted chart argument. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne KT3.Primitive
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


local notation "Model" => ComplexTangent.H

/-- The pointwise expressions to check in adapted coordinates. The
antisymmetrized derivative is the coordinate component of ∂, and the
tangential part is the ordinary restriction of cotangent vectors. -/
structure CotangentCharts (i : A.object ⟶ AX.object) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) (res : HolOne bx →ₗ[ℂ] HolOne by')
    (C : Primitive.Charts J (Model (q+1+1))) where
  coord : Coordinates C A U F.normal
  axis : ∀ j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
    C.w j z = Slice.last (q+1) 1 z 0 ∧ (Slice.last (q+1) 1 z = 0 → z ∈ C.Y j)
  coeff : HolOne bx → J → Model (q+1+1) → Model (q+1+1) →L[ℂ] ℂ
  changes : ∀ u, FormChanges C (coeff u)
  readTwo : J → Model (q+1+1) → Model (q+1+1) → Model (q+1+1) →
    (Forms AX).Form ⊤ 2 0 →ₗ[ℂ] ℂ
  formula : ∀ ω j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
    AnalyticAt ℂ (coeff ω j) z ∧ ∀ u v,
    fderiv ℂ (coeff ω j) z u v - fderiv ℂ (coeff ω j) z v u =
      readTwo j z u v ((metric AX).partialH ⊤ 1 0 (cycle bx ω).val)
  readY : J → Y → HolOne by' →ₗ[ℂ] Model (q+1) →L[ℂ] ℂ
  tangential : ∀ ω j y, y ∈ U j → ∀ u : Model (q+1),
    coeff ω j (coord.z j y) ((Slice.blocks (q+1) 1).symm (u, 0)) = readY j y (res ω) u
  y₀ : Y
  j₀ : J
  member : y₀ ∈ U j₀
  chart : X → Model (q+1+1)
  continuous : ContinuousAt chart (i.val.base y₀)
  center : chart (i.val.base y₀) = coord.z j₀ y₀
  readX : ∀ x, (Tangent.cotangent bx).V x ≃ₗ[ℂ] (Model (q+1+1) →L[ℂ] ℂ)
  evaluation : ∀ ω, ∀ᶠ x in 𝓝 (i.val.base y₀),
    coeff ω j₀ (chart x) = readX x (evaluateSection (Tangent.cotangent bx).data ω x)

variable {F} {C : Primitive.Charts J (Model (q+1+1))}
  {res : HolOne bx →ₗ[ℂ] HolOne by'}

def CotangentCharts.toFormCharts (a : F.CotangentCharts i bx by' res C)
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
    (gy : Fundamental.Metric by') : F.FormCharts AX (restrictForms gy res).toAddMonoidHom C where
  coord := a.coord
  axis := a.axis
  coeff := a.coeff
  changes := a.changes
  closed := by
    intro ω j p hp
    filter_upwards [a.formula ω j p hp] with z hz
    refine ⟨hz.1.differentiableAt, fun u v => sub_eq_zero.mp ?_⟩
    rw [hz.2 u v,KahlerOne.closed gx hx,map_zero]
  read := fun j p => if hp : p ∈ C.Y j then
    (a.readY j (a.coord.onto j p hp).choose).comp (holomorphic gy).toLinearMap else 0
  pullback := by
    intro ω j p hp u
    rw [dite_eq_left hp,LinearMap.comp_apply,LinearEquiv.coe_coe]
    let y := (a.coord.onto j p hp).choose
    have hy := (a.coord.onto j p hp).choose_spec
    change _ = a.readY j y ((holomorphic gy) ((holomorphic gy).symm (res ω))) u
    rw [LinearEquiv.apply_symm_apply]
    have h := a.tangential ω j y hy.1 u
    have he : a.coord.z j y = p := hy.2
    rw [he] at h
    exact h
  fiber := (Tangent.cotangent bx).V
  value := evaluateSection (Tangent.cotangent bx).data
  faithful := section_faithful (Tangent.cotangent bx).data
  frames := section_frames (Tangent.cotangent bx).data
  x₀ := i.val.base a.y₀
  j₀ := a.j₀
  chart := a.chart
  continuous := a.continuous
  center := a.center.symm ▸ a.coord.inside _ _ a.member
  evaluate := by
    intro ω
    filter_upwards [a.evaluation ω] with x h
    exact fun hz => (a.readX x).injective (h.symm.trans (hz.trans (map_zero _).symm))

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.CotangentCharts.toFormCharts
