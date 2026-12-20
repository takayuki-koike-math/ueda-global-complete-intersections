import ResidueComplex
import ExteriorNormalizedCharts
import GlobalStepOne

/-! # Serre comparison for the constructed complex with the transverse covector first

The chain map commutes with dbar. The trace on the boundary instead removes
the leftmost transverse differential. They differ by (-1)^q in degree q.
-/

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


namespace Transverse
def sign (q : ℕ) : ℂ := (-1)^q

theorem sign_ne : sign q ≠ 0 := by simp [sign]

theorem sign_sq : sign q * sign q = 1 := by rw [sign,← mul_pow]; simp

def trace (s : PoleForm hi bx by') :=
  sign q • (residueComplex hi bx by').res.onOpen q ⊤ s

def Tubes : Prop :=
  ∀ (s : PoleForm hi bx by') (θ : dualCycle by'), trace hi s = θ.val →
    (∃ w : dualCycle bx, (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
      derivative hi bx by' s) →
    ∀ a, NormalizedCharts hi gx gy (residueComplex hi bx by') a
      (antiCycle gy hy ((KahlerOne.sections i bx by') a)) s θ

variable (G : Tubes hi gx gy hy)

include G hx in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem residue_pairing (y : K by') (x : H1 AX) :
    pairing gx (Nat.add_comm 1 (q+1)) (connecting hi (adapted hi bx by') y) x =
      (SerreTube.factor * sign q) * pairing gy (Nat.add_comm 1 q) y (holLinear i x) := by
  obtain ⟨a,rfl⟩ := (conjugate gx hx).surjective x
  obtain ⟨w,s,θ,hs,hr,hθ,hw⟩ := actual_lift hi y
  have hθ' : trace hi s = (sign q • θ : dualCycle by').val := by
    unfold trace
    rw [hr]
    rfl
  have h := ((G s (sign q • θ) hθ' ⟨w,hs⟩ a).toKahlerPolarCharts.toPolarCharts hx hs).collar gx gy
  have hu : antiClass bx (antiCycle gx hx a) = conjugate gx hx a :=
    (dol_eq _ bx).trans (conjugate_class gx hx a).symm
  have hv : antiClass by' (antiCycle gy hy ((KahlerOne.sections i bx by') a)) =
      holLinear i (conjugate gx hx a) :=
    ((dol_eq _ by').trans (conjugate_class gy hy _).symm).trans
      (KahlerOne.compat_sections i gx hx gy hy a).symm
  have he := integral_of_collar hi gx gy h
  rw [integral_pairing,integral_pairing,hu,hv,map_smul,hθ,hw,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc] at he
  exact he

include G hx in
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem residue_transpose (y : K by') :
    connecting hi (adapted hi bx by') y = (SerreTube.factor * sign q) • transpose gx gy (holLinear i) y := by
  apply sub_eq_zero.mp
  apply (nondeg gx (Nat.add_comm 1 (q+1))).1
  intro x
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,map_smul,LinearMap.smul_apply,
    smul_eq_mul,transpose_apply,residue_pairing hi gx hx gy hy G]

def cohomologyDuality : ResidueDuality (H1 AX) (H1 A)
    (Serre.Group AX (pole i bx) q) (K by') (K bx) (holLinear i) :=
  (duality gx gy (holLinear i) (p := residue hi bx by') (ImageComparison.onCanonical hi by' q)
    (exact_of_scaled gx gy (holLinear i) (exact_sequence hi bx by')
      (ImageComparison.onCanonical hi by' q) (mul_ne_zero SerreTube.factor_ne sign_ne)
      (residue_transpose hi gx hx gy hy G))).testFirst

end Transverse
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.Transverse.residue_pairing
#print axioms KT3.LaurentFamily.Transverse.residue_transpose
#print axioms KT3.LaurentFamily.Transverse.cohomologyDuality
