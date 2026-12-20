module

public import LineCokernel
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Quotient coordinates on the divisor, including the zero stalk off the divisor -/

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

section Algebra
variable {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]

theorem quotient_read (I : Ideal K) (b : M ≃ₗ[K] K) (p : M →ₗ[K] N)
    (hp : Function.Surjective p) (he : ∀ z, p z = 0 ↔ b z ∈ I) :
    ∃ e : N ≃ₗ[K] (K ⧸ I), ∀ z, e (p z) = Ideal.Quotient.mk I (b z) := by
  let f := p.comp b.symm.toLinearMap
  have hs : Function.Surjective f := hp.comp b.symm.surjective
  have hk : LinearMap.ker f = I := by
    ext t
    change p (b.symm t) = 0 ↔ t ∈ I
    rw [he,LinearEquiv.apply_symm_apply]
  let u := f.quotKerEquivOfSurjective hs
  let v := Submodule.quotEquivOfEq (LinearMap.ker f) I hk
  refine ⟨u.symm.trans v, fun z => ?_⟩
  have hz : u.symm (p z) = (LinearMap.ker f).mkQ (b z) := by
    change _ = Submodule.Quotient.mk (p := LinearMap.ker f) (b z)
    rw [← LinearMap.quotKerEquivOfSurjective_symm_apply f hs]
    change _ = u.symm (p (b.symm (b z)))
    rw [LinearEquiv.symm_apply_apply]
  rw [LinearEquiv.trans_apply,hz]
  rfl
end Algebra

variable {R : LocRingSpC} {J : DefiningIdeal R}
    {W N : Modules.Mod R.space.toRingedSpace}
    (h : Rank J.asModule 1) (k : Rank W 1)
    (t : FiniteLocallyFree (InternalHom.scalars R.space.toRingedSpace))
    {p : J.poles W ⟶ N}

include h k t in
theorem reduce_short {z : J.inclusionLine W ≫ p = 0}
    (hs : (ShortComplex.mk _ _ z).ShortExact) (x : R.space) :
    ∃ w : LocalRing R x, w ∈ nonZeroDivisors (LocalRing R x) ∧
      J.atPoint x = Ideal.span {w} ∧
      ∃ (a : LineStalk.Frame (regularLine (R := R) W) x) (b : LineStalk.Frame (J.poles W) x)
        (e : stalk N x ≃ₗ[LocalRing R x] (LocalRing R x ⧸ J.atPoint x)),
        (∀ s, b (pointMap x (J.inclusionLine W) s) = w * a s) ∧
        (∀ s, e (pointMap x p s) = Ideal.Quotient.mk (J.atPoint x) (b s)) := by
  obtain ⟨w,hw,he,a,b,hb⟩ := coords h k t x
  obtain ⟨_,hex,ho⟩ := (TensorStalk.shortExact_iff _).mp hs x
  have hk (s : stalk (J.poles W) x) : pointMap x p s = 0 ↔ b s ∈ J.atPoint x := by
    rw [he,Ideal.mem_span_singleton]
    refine (hex s).trans ?_
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨a u,hb u⟩
    · rintro ⟨r,hr⟩
      exact ⟨a.symm r,b.injective ((hb _).trans
        ((congrArg (w * ·) (a.apply_symm_apply r)).trans hr.symm))⟩
  obtain ⟨e,hd⟩ := quotient_read (J.atPoint x) b (pointMap x p) ho hk
  exact ⟨w,hw,he,a,b,e,hb,hd⟩

end ANNS.ChapterIII.ComplexGeometry.DefiningIdeal
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.quotient_read
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.reduce_short
