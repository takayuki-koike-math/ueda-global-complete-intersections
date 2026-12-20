import KahlerOne
import CohomologyRestriction
import KahlerClosed

/-! # The Hodge square and the restriction subspace with the given metric. -/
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



open ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence HolBundle HolBundle.Presentation
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open ANNS.NonnegativeCohomology

namespace KT3.KahlerOne
noncomputable section
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {n d : ℕ} {AX : Atlas X} {A : Atlas Y} {bx : AX.Pure n} {by' : A.Pure d}
  (i : A.object ⟶ AX.object)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)
  (res : HolOne bx →ₗ[ℂ] HolOne by')

/-- Read a holomorphic cotangent section as a closed (1,0) form. -/
def cycle (b : AX.Pure n) (u : HolOne b) : cycles ((Forms AX).dbar ⊤ 1) 0 :=
  zeroEquiv ((Forms AX).dbar ⊤ 1) (fun _ w => (Forms AX).dbar_square w)
    ((Hodge.DeRham.oneFormSections b).symm u)

include hx in
theorem closed (u : HolOne bx) :
    (metric AX).partialH ⊤ 1 0 (cycle bx u).val = 0 :=
  (KahlerClosed.one_form gx hx (cycle bx u)).2

def restrictForms : HolOne bx →ₗ[ℂ] Space gy :=
  (holomorphic gy).symm.toLinearMap.comp res

abbrev image := LinearMap.range (restrictForms gy res)

def square
    (compat : ∀ u, holLinear i (conjugate gx hx u) = conjugate gy hy (res u)) :
    HodgeRestriction (HolOne bx) (Space gy) (StructureDual.H1 AX) (StructureDual.H1 A)
      (image gy res) where
  forms := restrictForms gy res
  classes := holLinear i
  hodgeX := conjugate gx hx
  hodgeY := hodge gy hy
  image := rfl
  naturality := by
    intro u
    change _ = conjugate gy hy ((holomorphic gy) ((holomorphic gy).symm (res u)))
    rw [LinearEquiv.apply_symm_apply]
    exact compat u

end
end KT3.KahlerOne
#print axioms KT3.KahlerOne.cycle
#print axioms KT3.KahlerOne.closed
#print axioms KT3.KahlerOne.square
