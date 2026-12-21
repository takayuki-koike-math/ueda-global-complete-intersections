import InducedMetric
import SliceAtlasBranch
import ANNS.ChapterIII.ProperInclusion

/-! # Kähler metrics of the directional slices

The metric pulled back from the ambient manifold to the base is unchanged
if one first restricts it to the slice and then to the hypersurface.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace InducedMetric
open Matrix OneOne
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {AX : Atlas X} {A : Atlas Y} {B : Atlas Z} {n m l : ℕ}
    {F : Y → X} {G : Z → Y} (bz : B.Pure l) (by' : A.Pure m)
    (hf : A.Immersion AX F) (hg : B.Immersion A G)

include hf hg in
theorem differential_comp (bx : AX.Pure n) (z : Z) :
    differential bz bx (F ∘ G) z =
      differential by' bx F (G z) * differential bz by' G z := by
  have h₁ := (Atlas.coordinates (bz.admitted z) (by'.admitted (G z))
    (bz.mem z) (by'.mem (G z))).mp (hg z).1
  have h₂ := (Atlas.coordinates (by'.admitted (G z)) (bx.admitted (F (G z)))
    (by'.mem (G z)) (bx.mem (F (G z)))).mp (hf (G z)).1
  have e := Chart.deriv_comp h₂ h₁ (bz.mem z) (by'.mem (G z))
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [← mulVec_mulVec,differential,Jacobian.hol_mulVec]
  exact DFunLike.congr_fun e _

theorem induced_comp {bx : AX.Pure n} (gx : Fundamental.Metric bx) :
    induced bz hg (induced by' hf gx) = induced bz (hf.comp hg) gx := by
  apply Subtype.ext
  funext z
  change pull (pull (gx.val (F (G z))) (differential by' bx F (G z)))
    (differential bz by' G z) =
    pull (gx.val (F (G z))) (differential bz bx (F ∘ G) z)
  rw [differential_comp bz by' hf hg bx z]
  simp only [pull,conjTranspose_mul,transpose_transpose,Matrix.mul_assoc]

end InducedMetric

namespace CI

section Submanifold
variable {X : Type} [TopologicalSpace X] {AX : Atlas X} {S : Set X}
    {N n : ℕ} {bx : AX.Pure N} (h : IsSubmanifold AX S)
    (bs : h.atlas.Pure n) (gx : Fundamental.Metric bx)

def sliceMetric : Fundamental.Metric bs :=
  InducedMetric.induced bs h.immersion gx

theorem sliceMetric_kahler (hx : gx.Kahler) : (sliceMetric h bs gx).Kahler :=
  InducedMetric.induced_kahler bs h.immersion gx hx

end Submanifold

section Factorization
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {S : Set X}
    {N n m : ℕ} {bx : AX.Pure N} (h : IsSubmanifold AX S)
    (bs : h.atlas.Pure n) (gx : Fundamental.Metric bx)
    (i : A.object ⟶ AX.object) (hi : ∀ y : Y, i.val.base y ∈ S)
    (hp : ClosedEmbedding.Presentation i)

include hp in
theorem sliceLift_immersion : A.Immersion h.atlas (sliceLift h i hi).val.base :=
  ResidueStalks.immersion (X := TopCat.of S) (AX := h.atlas)
    (sliceLift_presentation h i hi hp)

theorem sliceMetric_base (by' : A.Pure m) :
    InducedMetric.induced by' (sliceLift_immersion h i hi hp) (sliceMetric h bs gx) =
      InducedMetric.induced by' (ResidueStalks.immersion hp) gx :=
  InducedMetric.induced_comp by' bs h.immersion (sliceLift_immersion h i hi hp) gx

end Factorization

open Descent Descent.Frame
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {N n r : ℕ} {M : Modules.Mod AX.object.space.toRingedSpace}
    {bx : AX.Pure N} (i : A.object ⟶ AX.object)
    (s : Fin (r+1) → Frame.sec M ⊤) (v : H r)
    (hM : Modules.Invertible M) (hr : Regular bx s v) (hd : N = n+r)

variable [Nonempty Y] (gx : Fundamental.Metric bx)

def branchMetric : Fundamental.Metric (branch_pure i s v hM hr hd) :=
  sliceMetric (branch_submanifold i s v hM hr hd) (branch_pure i s v hM hr hd) gx

theorem branchMetric_kahler (hx : gx.Kahler) : (branchMetric i s v hM hr hd gx).Kahler :=
  sliceMetric_kahler _ _ gx hx

end CI
end KT3
end

#print axioms KT3.InducedMetric.differential_comp
#print axioms KT3.InducedMetric.induced_comp
#print axioms KT3.CI.sliceMetric_kahler
#print axioms KT3.CI.sliceMetric_base
#print axioms KT3.CI.branchMetric_kahler
