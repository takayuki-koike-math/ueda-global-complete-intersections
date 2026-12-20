import ExteriorCollar
import SerreDolbeaultLift

/-! # From local pole representatives to the comparison of Serre integrals -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open KT3.StructureDual KT3.CanonicalDual
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 8000

namespace KT3.SerreRestriction
noncomputable section
open IdealSequence ResidueCohomology SerreTube
variable {X Y : TopCat.{0}}
    [SecondCountableTopology X] [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')

/-- A single exterior representative supplies the interior derivative and the
boundary reading. The cutoff and both Stokes comparisons are consequences. -/
def PolarCharts (i : A.object ⟶ AX.object) (u : Anti AX) (v : Anti A)
    (w : dualCycle bx) (θ : dualCycle by') : Prop :=
  ∃ (ρ : X → ℝ) (P : Normal.Patch Y (q+1)), Continuous ρ ∧
    (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧
    P.theta = Serre.Excision.density (E := line A) gy v.val θ.val ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ C : Charts gx gy (outside ρ t) P t,
      Nonempty (C.Primitive (V := line AX) u.val w.val)

omit [SecondCountableTopology X] [T2Space Y] in
theorem PolarCharts.collar {u : Anti AX} {v : Anti A} {w : dualCycle bx} {θ : dualCycle by'}
    (h : PolarCharts gx gy i u v w θ) : Collar gx gy i u v w θ := by
  obtain ⟨ρ,P,hc,hp,hr,he⟩ := h
  exact collar_of_charts hc hp hr he

variable (R : ResidueForms hi ι p) {I : Type} (u : I → Anti AX) (v : I → Anti A)

def LocalLifts : Prop :=
  ∀ θ : dualCycle by', ∃ a : PoleForm hi bx by',
    R.res.onOpen q ⊤ a = θ.val ∧ R.incl.Divisible (derivative hi bx by' a) ∧
    ∀ w : dualCycle bx, R.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' a →
      ∀ j, PolarCharts gx gy i (u j) (v j) w θ

theorem LocalLifts.toLifts (frames : ResidueStalks.HasFrames ι p)
    (hinj : ∀ U, Function.Injective (R.incl.onOpen (q+1) U))
    (hnext : Function.Injective (R.incl.onOpen (q+1+1) ⊤))
    (h : LocalLifts hi gx gy R u v) :
    Lifts gx gy ((boundary (ResidueStalks.short hi frames) q).comp
      (ImageComparison.onCanonical hi by' q).symm.toLinearMap) i u v := by
  apply lifts_of_dbar hi gx gy frames R hinj hnext
  intro θ
  obtain ⟨a,ha,hd,hc⟩ := h θ
  exact ⟨a,ha,hd,fun w hw j => (hc w hw j).collar gx gy⟩

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PolarCharts.collar
#print axioms KT3.SerreRestriction.LocalLifts.toLifts
