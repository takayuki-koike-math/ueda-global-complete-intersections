import ResidueStalks

/-! # The canonical inclusion into forms with a simple pole -/
open CategoryTheory TopologicalSpace Opposite
open scoped Classical nonZeroDivisors
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Coherence ANNS.ChapterII.SheafModules
open KT3.IdealSequence KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 210000

namespace KT3.ResidueStalks
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {d : ℕ} {bx : AX.Pure (d+1)} {by' : A.Pure d} {i : A.object ⟶ AX.object}


def applySecond {R : AlgebraicGeometry.RingedSpace.{0}} (W : Modules.Mod R)
    {M N : Modules.Mod R} (u : M ⟶ N) :
    (Modules.tensor M).obj W ⟶ (Modules.tensor N).obj W :=
  (RankDescent.tensorSecond W).map (X := M) (Y := N) u

def twistMap {M N : Serre.Coefficients AX} (b : AX.Pure (d+1)) (f : M ⟶ N) :
    Serre.twist b N ⟶ Serre.twist b M :=
  applySecond (R := AX.object.space.toRingedSpace) (Tangent.omega b (d+1))
    (M := InternalHom.dual N) (N := InternalHom.dual M) (InternalHom.dualMap f)

/-- Contravariance in the ideal, with Ωⁿ fixed. -/
def includePole (i : A.object ⟶ AX.object) (b : AX.Pure (d+1)) :
    canonical b ⟶ pole i b :=
  twistMap (M := sheaf i) (N := trivial AX) b (defining i).sub.ι

variable {j : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ image i by'}

private def scale {R : Type} [CommRing R] (a b : R) (h : a*b = 1) : R ≃+ R where
  toFun t := a*t
  invFun t := b*t
  left_inv t := by change b * (a * t) = t; rw [← mul_assoc, mul_comm b, h, one_mul]
  right_inv t := by change a * (b * t) = t; rw [← mul_assoc, h, one_mul]
  map_add' _ _ := mul_add _ _ _

/-- Changing the defining equation only changes the regular frame.
The frame on K_X(Y) and the residue frame can be kept fixed. -/
theorem changeEquation {x : X} {u w : LocalRing AX.object x} (f : Frames j p x u)
    (hw : w ∈ nonZeroDivisors (LocalRing AX.object x))
    (he : Ideal.span {u} = Ideal.span {w}) : Nonempty (Frames j p x w) := by
  have hu : u ∈ Ideal.span {w} := he ▸ Ideal.subset_span (Set.mem_singleton u)
  have hv : w ∈ Ideal.span {u} := he.symm ▸ Ideal.subset_span (Set.mem_singleton w)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hv
  have hab : a*b = 1 := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hw).1
    rw [mul_sub, ← mul_assoc, ← ha, ← hb, mul_one, sub_self]
  refine ⟨⟨f.regular.trans (scale a b hab), f.simple, f.along, ?_, f.residue_eq⟩⟩
  intro z
  change f.simple (atGerm j x z) = w * (a * f.regular z)
  rw [f.include_eq, ← mul_assoc, ← ha]

/-- It suffices to exhibit a single adapted local equation at each point. -/
def Adapted (j : canonical bx ⟶ pole i bx) (p : pole i bx ⟶ image i by') :=
  ∀ x : X, ∃ w : LocalRing AX.object x, (defining i).atPoint x = Ideal.span {w} ∧
    Nonempty (Frames j p x w)

theorem Adapted.frames (h : Adapted j p) : HasFrames j p := by
  intro x w hw he
  obtain ⟨u, hu, ⟨f⟩⟩ := h x
  exact changeEquation f hw (hu.symm.trans he)

end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.includePole
#print axioms KT3.ResidueStalks.changeEquation
#print axioms KT3.ResidueStalks.Adapted.frames
