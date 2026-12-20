import SerreBoundary
import DolbeaultBoundary

/-! # A geometric sufficient condition for SerreRestriction.Lifts

The middle bundle is the dual of the actual ideal line of the hypersurface.
The input is a smooth lift whose differential is locally divisible, together
with the exterior and collar calculation. The global quotient, closedness and
comparison with the module boundary are proved here.
-/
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

abbrev idealBundle (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :=
  Gluing.ofModule (A := AX) (rank_one hi bx by')

def idealIso (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :
    IdealSequence.sheaf i ≅ (idealBundle hi bx by').sheaf :=
  Gluing.sectionIso (A := AX) (rank_one hi bx by')

abbrev ResidueForms (ι : canonical bx ⟶ pole i bx)
    (p : pole i bx ⟶ ResidueStalks.image i by') :=
  DolbeaultExt.Sequence (b := bx) (c := by') i
    (iso AX) (idealIso hi bx by') (iso A) ι p

abbrev PoleForm (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :=
  (dualPresentation (idealBundle hi bx by')).Form ⊤ (q+1+1) q

abbrev derivative (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :=
  (dualPresentation (idealBundle hi bx by')).dbar ⊤ (q+1+1) q

variable (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (frames : ResidueStalks.HasFrames ι p) (R : ResidueForms hi ι p)
    {I : Type} {u : I → Anti AX} {v : I → Anti A}

theorem lifts_of_dbar
    (hinj : ∀ U, Function.Injective (R.incl.onOpen (q+1) U))
    (hnext : Function.Injective (R.incl.onOpen (q+1+1) ⊤))
    (lift : ∀ θ : dualCycle by', ∃ a : PoleForm hi bx by',
      R.res.onOpen q ⊤ a = θ.val ∧ R.incl.Divisible (derivative hi bx by' a) ∧
      ∀ w : dualCycle bx, R.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' a →
        ∀ j, Collar gx gy i (u j) (v j) w θ) :
    Lifts gx gy ((boundary (ResidueStalks.short hi frames) q).comp
      (ImageComparison.onCanonical hi by' q).symm.toLinearMap) i u v := by
  intro θ
  obtain ⟨a,ha,hd,hc⟩ := lift θ
  obtain ⟨w,hw,_⟩ := R.incl.of_local hinj _ hd
  let z : dualCycle bx := ⟨w, R.closed q hnext a w hw⟩
  exact ⟨z, R.boundary hi (ResidueStalks.short hi frames) q θ a ha z hw, hc z hw⟩

end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.idealIso
#print axioms KT3.SerreRestriction.lifts_of_dbar
