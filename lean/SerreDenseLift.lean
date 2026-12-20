import SerreDolbeaultLift
import DenseInjection

/-! # Lifts for the residue sequence from ordinary frame data off the divisor -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.NonnegativeCohomology
open KT3.StructureDual KT3.CanonicalDual KT3.DolbeaultExt
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 8400

namespace KT3.SerreRestriction
noncomputable section
open IdealSequence ResidueCohomology
variable {X Y : TopCat.{0}}
    [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}

variable (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (frames : ResidueStalks.HasFrames ι p) (R : ResidueForms hi ι p)
    {I : Type} {u : I → Anti AX} {v : I → Anti A}

/-- Pointwise injectivity in the two degrees in which a quotient and its
differential occur. No infinitesimal condition is imposed along the divisor. -/
def ExteriorInjective : Prop :=
  ∀ x : X, x ∉ Set.range i.val.base →
    R.incl.InjectiveAt (q+1) x ∧ R.incl.InjectiveAt (q+1+1) x

omit [CompactSpace X] [CompactSpace Y] [T2Space Y] in
theorem exterior_of_scalar
    (h : ∀ x : X, x ∉ Set.range i.val.base →
      R.incl.ScalarAt (q+1) x ∧ R.incl.ScalarAt (q+1+1) x) :
    ExteriorInjective hi R :=
  fun x hx => ⟨DolbeaultExt.FormMap.ScalarAt.injective _ (h x hx).1,
    DolbeaultExt.FormMap.ScalarAt.injective _ (h x hx).2⟩

theorem lifts_of_exterior
    (hout : ExteriorInjective hi R)
    (lift : ∀ θ : dualCycle by', ∃ a : PoleForm hi bx by',
      R.res.onOpen q ⊤ a = θ.val ∧ R.incl.Divisible (derivative hi bx by' a) ∧
      ∀ w : dualCycle bx, R.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' a →
        ∀ j, Collar gx gy i (u j) (v j) w θ) :
    Lifts gx gy ((boundary (ResidueStalks.short hi frames) q).comp
      (ImageComparison.onCanonical hi by' q).symm.toLinearMap) i u v := by
  have hd := dense_outside_pure hi bx by'
  exact lifts_of_dbar hi gx gy frames R
    (R.incl.injective_of_dense hd (fun x hx => (hout x hx).1))
    (R.incl.injective_of_dense hd (fun x hx => (hout x hx).2) ⊤) lift

end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.exterior_of_scalar
#print axioms KT3.SerreRestriction.lifts_of_exterior
