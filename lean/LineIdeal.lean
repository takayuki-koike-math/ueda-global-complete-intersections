module

public import LineStalkCoordinates
public import ANNS.ChapterIII.DefiningIdeal
public import ANNS.ChapterII.RankDescentTransport
public import ANNS.ChapterII.TensorStalkExact

/-! # The inclusion of a line ideal on stalks, in the local ring of a complex space -/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open scoped Classical nonZeroDivisors
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open ANNS.ChapterIII.ComplexGeometry
namespace ANNS.ChapterIII.ComplexGeometry.DefiningIdeal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

variable {R : LocRingSpC} (J : DefiningIdeal R) (x : R.space)

def intoRing : stalk J.asModule x →ₗ[LocalRing R x] LocalRing R x :=
  (StalkHom.ringEquiv (X := R.space.toRingedSpace) x).toLinearMap.comp
    (pointMap x J.sub.ι)

theorem intoRing_injective : Function.Injective (J.intoRing x) :=
  (StalkHom.ringEquiv (X := R.space.toRingedSpace) x).injective.comp
    ((SheafModules.mono_iff_injective_stalkMap (X := R.space.toTopCat) J.sub.ι).mp
      inferInstance x)

variable {x} {U : Opens R.space}

theorem intoRing_germ (hx : x ∈ U) (s : sec J.asModule U) :
    J.intoRing x (germ J.asModule hx s) = R.space.presheaf.germ U x hx s.val := by
  rw [intoRing, LinearMap.comp_apply, pointMap_germ]
  exact StalkHom.ringEquiv_germ (X := R.space.toRingedSpace) hx s.val

theorem range_intoRing (x : R.space) :
    LinearMap.range (J.intoRing x) = J.atPoint x := by
  ext z
  rw [J.mem_atPoint]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨U,_,hu,s,rfl⟩ := rep (show x ∈ (⊤ : Opens R.space) from trivial) a
    exact ⟨U,hu,s.val,s.property,(J.intoRing_germ hu s).symm⟩
  · rintro ⟨U,hu,s,hs,rfl⟩
    exact ⟨germ J.asModule hu ⟨s,hs⟩, J.intoRing_germ hu _⟩

variable (a : LineStalk.Frame J.asModule x)

def equation : LocalRing R x := J.intoRing x (a.symm 1)

theorem intoRing_eq (s : stalk J.asModule x) :
    J.intoRing x s = J.equation a * a s :=
  LineStalk.coeff a (StalkHom.ringEquiv (X := R.space.toRingedSpace) x)
    (pointMap x J.sub.ι) s

theorem equation_span : J.atPoint x = Ideal.span {J.equation a} := by
  rw [← J.range_intoRing]
  ext z
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨a s,J.intoRing_eq a s⟩
  · rintro ⟨t,rfl⟩
    exact ⟨a.symm t,by rw [J.intoRing_eq a, LinearEquiv.apply_symm_apply]⟩

theorem equation_regular : J.equation a ∈ nonZeroDivisors (LocalRing R x) := by
  have h (t : LocalRing R x) (ht : J.equation a * t = 0) : t = 0 := by
    apply a.symm.injective
    apply J.intoRing_injective
    rw [map_zero, map_zero, J.intoRing_eq a, LinearEquiv.apply_symm_apply, ht]
  exact mem_nonZeroDivisors_iff.mpr ⟨h, fun t ht => h t ((mul_comm _ _).trans ht)⟩

end ANNS.ChapterIII.ComplexGeometry.DefiningIdeal
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.range_intoRing
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.equation_span
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.equation_regular
