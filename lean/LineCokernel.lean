module

public import LineIdeal
public import Mathlib.CategoryTheory.Abelian.Exact

/-! # The twist of an invertible ideal by duality and its quotient -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk LineStalk
open scoped Classical nonZeroDivisors

namespace ANNS.ChapterIII.ComplexGeometry.DefiningIdeal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6600

variable {R : LocRingSpC} (J : DefiningIdeal R)
    (W : Modules.Mod R.space.toRingedSpace)

abbrev regularLine := twist W (InternalHom.scalars R.space.toRingedSpace)
abbrev poles := twist W J.asModule

def inclusionLine : regularLine (R := R) W ⟶ J.poles W :=
  precomp W (M := J.asModule) (N := InternalHom.scalars R.space.toRingedSpace) J.sub.ι

variable {J W} (h : Rank J.asModule 1) (k : Rank W 1)
  (t : FiniteLocallyFree (InternalHom.scalars R.space.toRingedSpace))

include h k t in
theorem coords (x : R.space) :
    ∃ w : LocalRing R x, w ∈ nonZeroDivisors (LocalRing R x) ∧
    J.atPoint x = Ideal.span {w} ∧
    ∃ (a : LineStalk.Frame (regularLine (R := R) W) x) (b : LineStalk.Frame (J.poles W) x),
      ∀ z, b (pointMap x (J.inclusionLine W) z) = w * a z := by
  obtain ⟨e⟩ := exists_coord h x
  obtain ⟨l⟩ := exists_coord k x
  let s := StalkHom.ringEquiv (X := R.space.toRingedSpace) x
  exact ⟨J.equation e,J.equation_regular e,J.equation_span e,
    readTwist l s t,readTwist l e h.finite,read_precomp l e s h.finite t J.sub.ι⟩

include h k t in
theorem inclusion_mono : Mono (J.inclusionLine W) := by
  apply (TensorStalk.mono_iff _).mpr
  intro x u v huv
  obtain ⟨w,hw,_,a,b,hb⟩ := coords h k t x
  apply a.injective
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff.mp hw).1
  rw [mul_sub, ← hb, ← hb, huv, sub_self]

include h k t in
theorem quotient_short :
    (ShortComplex.mk (J.inclusionLine W) (cokernel.π (J.inclusionLine W))
      (cokernel.condition _)).ShortExact := by
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) (inclusion_mono h k t)
    (by infer_instance)

end ANNS.ChapterIII.ComplexGeometry.DefiningIdeal
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.coords
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.inclusion_mono
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.quotient_short
