import StepOneClasses
import KahlerPullback
import SerreBoundary
import PaperOrder
import ExteriorCharts
import PoleInclusion
import ParallelRealization

/-! # Proposition 4.1 with Hodge and Serre naturality on representatives -/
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
set_option maxHeartbeats 950000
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
  {p : pole i bx ⟶ ResidueStalks.image i by'}
  (frames : ResidueStalks.Adapted (ResidueStalks.includePole i bx) p)

open SerreRestriction ResidueCohomology

/-- The actual Ext connecting map transported through the closed direct image. -/
def connecting : K by' →ₗ[ℂ] K bx :=
  (boundary (ResidueStalks.short hi frames.frames) q).comp
    (ImageComparison.onCanonical hi by' q).symm.toLinearMap

def ExteriorLifts : Prop :=
  Lifts gx gy (connecting hi frames) i (antiCycle gx hx)
    (fun a => antiCycle gy hy ((KahlerOne.sections i bx by') a))


variable (hl : ExteriorLifts hi gx hx gy hy frames)

include hl in
omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem connecting_eq (y : K by') :
    connecting hi frames y = SerreTube.factor • transpose gx gy (holLinear i) y := by
  have au (a : HolOne bx) : antiClass bx (antiCycle gx hx a) = conjugate gx hx a :=
    (dol_eq _ bx).trans (conjugate_class gx hx a).symm
  have av (a : HolOne by') : antiClass by' (antiCycle gy hy a) = conjugate gy hy a :=
    (dol_eq _ by').trans (conjugate_class gy hy a).symm
  apply boundary_transpose hi gx gy (holLinear i) (connecting hi frames)
    (u := antiCycle gx hx) (v := fun a => antiCycle gy hy ((KahlerOne.sections i bx by') a)) _ _ hl y
  · intro x
    obtain ⟨a,rfl⟩ := (conjugate gx hx).surjective x
    exact ⟨a,au a⟩
  · intro a
    exact (congrArg (holLinear i) (au a)).trans
      ((KahlerOne.compat_sections i gx hx gy hy a).trans (av _).symm)

def sequenceDuality : ResidueDuality (H1 AX) (H1 A)
    (Serre.Group AX (pole i bx) q) (K by') (K bx) (holLinear i) :=
  (duality gx gy (holLinear i) (p := p) (ImageComparison.onCanonical hi by' q)
    (exact_of_scaled gx gy (holLinear i) (ResidueStalks.short hi frames.frames)
      (ImageComparison.onCanonical hi by' q) SerreTube.factor_ne
      (connecting_eq hi gx hx gy hy frames hl))).testFirst

include hl in
omit [ConnectedSpace Y] in
theorem normalized_residue
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy (KahlerOne.sections i bx by'))ᗮ) (hu : ‖v‖ = 1) :
    ∃ ξ : Serre.Group AX (pole i bx) q,
      ∀ u θ, antiClass by' u = hodge gy hy v →
        CanonicalDual.project (iso A) by' q θ =
          (ImageComparison.onCanonical hi by' q) (induced p q ξ) →
        testFirst gy u θ = 1 := by
  have := KahlerOne.finite gy
  let R := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
  let S := sequenceDuality hi gx hx gy hy frames hl
  obtain ⟨ξ,hξ⟩ := R.residue_pairing S hv hu
  change -pairing gy (Nat.add_comm 1 q) ((ImageComparison.onCanonical hi by' q) (induced p q ξ)) (hodge gy hy v) = 1 at hξ
  refine ⟨ξ,?_⟩
  intro u θ hU hθ
  rw [testFirst_pairing, hU, hθ]
  exact hξ

/-- The vanishing, exactness, choice of class, correction, and final
contradiction use the same cohomology maps and the same residue. -/
theorem uniform_of_naturality
    (conn : ∀ j, IsConnected (U j : Set Y))
    (noExt : ∀ m : ℕ, 0 < m → ∀ g,
      pullUnit i g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' (KahlerOne.sections i bx by') C)
    (D : EllipticFamily (KahlerOne.image gy (KahlerOne.sections i bx by')) E (Serre.Group AX (pole i bx) (q+1)))
    (R : DolbeaultRead (D.C 0) (idealLine hi bx by') (q+1+1) q)
    (charts :
      let r := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
      F.ParallelRealization (HodgeGauge.gauge (realEquiv gy hy) r) r
        (sequenceDuality hi gx hx gy hy frames hl) D
        (fun ξ => R.prev.symm (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val)) :
    F.Uniform := by
  have := KahlerOne.finite gy
  let r := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
  have hw := (F.lemma43 (pullUnit i) noExt r (a.toFormCharts gx hx gy)
    hi by' gx (compareDirect i) (compare_restrict i)).2.2.2
  exact F.uniform_of_regular conn (realEquiv gx hx) (realEquiv gy hy) (pullUnit i) noExt r
    (sequenceDuality hi gx hx gy hy frames hl)
    (pullReal i) (pull_real i) (pull_turn i) D hw _ (R.closed (idealLineIso hi bx by') bx)
    (ParallelRealization.toRegularized F charts)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.connecting_eq
#print axioms KT3.LaurentFamily.sequenceDuality
#print axioms KT3.LaurentFamily.normalized_residue
#print axioms KT3.LaurentFamily.uniform_of_naturality
