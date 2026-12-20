import GlobalResidue
import LocalSerreLifts
import RealizedBoundary
import NaturalEstimate

/-! # Serre naturality for the constructed residue sequence -/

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

abbrev GlobalComplex (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :=
  ResidueForms hi (includePole i bx) (residue hi bx by')

variable (S : GlobalComplex hi bx by')

/- Given the two maps on forms, every class admits a representative θ
and a pole form s with residue θ and prescribed regular differential. -/
omit [PreconnectedSpace X] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem lift_boundary (y : K by') :
    ∃ (w : dualCycle bx) (s : PoleForm hi bx by') (θ : dualCycle by'),
      S.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' s ∧
      S.res.onOpen q ⊤ s = θ.val ∧ CanonicalDual.project (iso A) by' q θ = y ∧
      CanonicalDual.project (iso AX) bx (q+1) w =
        connecting hi (adapted hi bx by') y :=
  S.realize hi (exact_sequence hi bx by') q y

/-- Only the local interpretation of the integral on the complement
and its boundary is requested for representatives satisfying the two equations. -/
def ReadsPole : Prop :=
  ∀ (w : dualCycle bx) (s : PoleForm hi bx by') (θ : dualCycle by'),
    S.incl.onOpen (q+1) ⊤ w.val = derivative hi bx by' s →
    S.res.onOpen q ⊤ s = θ.val →
    ∀ a, PolarCharts gx gy i (antiCycle gx hx a)
      (antiCycle gy hy ((KahlerOne.sections i bx by') a)) w θ

variable (reading : ReadsPole hi gx hx gy hy S)

include reading in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem residue_pairing (y : K by') (x : H1 AX) :
    pairing gx (Nat.add_comm 1 (q+1)) (connecting hi (adapted hi bx by') y) x =
      SerreTube.factor * pairing gy (Nat.add_comm 1 q) y (holLinear i x) := by
  obtain ⟨a,rfl⟩ := (conjugate gx hx).surjective x
  obtain ⟨w,s,θ,hs,hr,hθ,hw⟩ := lift_boundary hi S y
  have h := (reading w s θ hs hr a).collar gx gy
  have hu : antiClass bx (antiCycle gx hx a) = conjugate gx hx a :=
    (dol_eq _ bx).trans (conjugate_class gx hx a).symm
  have hv : antiClass by' (antiCycle gy hy ((KahlerOne.sections i bx by') a)) =
      holLinear i (conjugate gx hx a) :=
    ((dol_eq _ by').trans (conjugate_class gy hy _).symm).trans
      (KahlerOne.compat_sections i gx hx gy hy a).symm
  have he := integral_of_collar hi gx gy h
  rw [integral_pairing,integral_pairing,hu,hv,hθ,hw] at he
  exact he

include reading in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem residue_transpose (y : K by') :
    connecting hi (adapted hi bx by') y = SerreTube.factor • transpose gx gy (holLinear i) y := by
  apply sub_eq_zero.mp
  apply (nondeg gx (Nat.add_comm 1 (q+1))).1
  intro x
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,map_smul,LinearMap.smul_apply,
    smul_eq_mul,transpose_apply,residue_pairing hi gx hx gy hy S reading]

def globalDuality : ResidueDuality (H1 AX) (H1 A)
    (Serre.Group AX (pole i bx) q) (K by') (K bx) (holLinear i) :=
  (duality gx gy (holLinear i) (p := residue hi bx by') (ImageComparison.onCanonical hi by' q)
    (exact_of_scaled gx gy (holLinear i) (exact_sequence hi bx by')
      (ImageComparison.onCanonical hi by' q) SerreTube.factor_ne
      (residue_transpose hi gx hx gy hy S reading))).testFirst

include reading in
theorem global_normalized_residue
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy (KahlerOne.sections i bx by'))ᗮ) (hu : ‖v‖ = 1) :
    ∃ ξ : Serre.Group AX (pole i bx) q,
      ∀ u θ, antiClass by' u = hodge gy hy v →
        CanonicalDual.project (iso A) by' q θ =
          (ImageComparison.onCanonical hi by' q) (induced (residue hi bx by') q ξ) →
        testFirst gy u θ = 1 := by
  have := KahlerOne.finite gy
  let R := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
  let D := globalDuality hi gx hx gy hy S reading
  obtain ⟨ξ,hξ⟩ := R.residue_pairing D hv hu
  change -pairing gy (Nat.add_comm 1 q) ((ImageComparison.onCanonical hi by' q) (induced (residue hi bx by') q ξ)) (hodge gy hy v) = 1 at hξ
  refine ⟨ξ,?_⟩
  intro u θ hU hθ
  rw [testFirst_pairing, hU, hθ]
  exact hξ

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.lift_boundary
#print axioms KT3.LaurentFamily.residue_pairing
#print axioms KT3.LaurentFamily.residue_transpose
#print axioms KT3.LaurentFamily.globalDuality
#print axioms KT3.LaurentFamily.global_normalized_residue
