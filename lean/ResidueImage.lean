import GlobalGeometry
import StepOneClasses

/-! # The image of the global residue in Step 1 -/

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
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open SerreRestriction ResidueCohomology
open ResidueStalks (includePole)
open ResidueStalks.Global (residue adapted exact_sequence)


def cohomologicalResidue (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :
    Serre.Group AX (pole i bx) q →ₗ[ℂ] K by' :=
  (ImageComparison.onCanonical hi by' q).toLinearMap.comp (induced (residue hi bx by') q)

omit [PreconnectedSpace X] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space Y] in
theorem global_exact :
    Function.Exact (cohomologicalResidue hi bx by') (connecting hi (adapted hi bx by')) :=
  transported (exact_sequence hi bx by') (ImageComparison.onCanonical hi by' q)

include hx hy in
omit [SecondCountableTopology Y] in
theorem global_segment
    (noExt : ∀ m : ℕ, 0 < m → ∀ g,
      pullUnit i g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' (KahlerOne.sections i bx by') C) :
    Function.Exact (cohomologicalResidue hi bx by') (connecting hi (adapted hi bx by')) ∧
      Function.Surjective (connecting hi (adapted hi bx by')) := by
  have h := F.vanishings_and_segment hi noExt gx hx gy hy (KahlerOne.sections i bx by')
    (KahlerOne.compat_sections i gx hx gy hy) a (adapted hi bx by').frames
  exact h.2.2.2.2

variable (S : GlobalComplex hi bx by') (G : TubeCharts hi gx gy hy S)

include G hx in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem residue_annihilator (θ : dualCycle by') :
    (∃ Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q,
      CanonicalDual.project (iso A) by' q (S.res.mapCycle q Ξ) =
      CanonicalDual.project (iso A) by' q θ) ↔
    ∀ a : HolOne bx, testFirst gy
      (antiCycle gy hy (KahlerOne.sections i bx by' a)) θ = 0 := by
  let y := CanonicalDual.project (iso A) by' q θ
  have h₁ : (∃ Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q,
      CanonicalDual.project (iso A) by' q (S.res.mapCycle q Ξ) = y) ↔
      ∃ ξ, cohomologicalResidue hi bx by' ξ = y := by
    constructor
    · rintro ⟨Ξ,hΞ⟩
      exact ⟨CanonicalDual.project (idealLineIso hi bx by') bx q Ξ,
        (trace_representative hi S _ Ξ rfl).symm.trans hΞ⟩
    · rintro ⟨ξ,hξ⟩
      obtain ⟨Ξ,hΞ⟩ := CanonicalDual.onto (idealLineIso hi bx by') bx q ξ
      exact ⟨Ξ,(trace_representative hi S ξ Ξ hΞ).trans hξ⟩
  refine h₁.trans (((global_exact hi (bx := bx) (by' := by') y).symm).trans ?_)
  rw [connecting_transpose hi gx hx gy hy S G,smul_eq_zero,or_iff_right SerreTube.factor_ne]
  let t := transpose gx gy (holLinear i) y
  have he (a : HolOne bx) :
      testFirst gy (antiCycle gy hy (KahlerOne.sections i bx by' a)) θ =
      -pairing gx (Nat.add_comm 1 (q+1)) t (conjugate gx hx a) := by
    have h : antiClass by' (antiCycle gy hy (KahlerOne.sections i bx by' a)) =
        holLinear i (conjugate gx hx a) :=
      ((dol_eq _ by').trans (conjugate_class gy hy _).symm).trans
        (KahlerOne.compat_sections i gx hx gy hy a).symm
    rw [testFirst_pairing,h]
    exact congrArg Neg.neg (transpose_apply gx gy (holLinear i) y (conjugate gx hx a)).symm
  constructor
  · intro h a
    change t = 0 at h
    rw [he,h,map_zero,LinearMap.zero_apply,neg_zero]
  · intro h
    apply (nondeg gx (Nat.add_comm 1 (q+1))).1
    intro x
    obtain ⟨a,rfl⟩ := (conjugate gx hx).surjective x
    exact neg_eq_zero.mp ((he a).symm.trans (h a))

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.global_exact
#print axioms KT3.LaurentFamily.global_segment
#print axioms KT3.LaurentFamily.residue_annihilator
