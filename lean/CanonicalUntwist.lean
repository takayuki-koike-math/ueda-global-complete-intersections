import StructureDual
import ANNS.ChapterII.InternalHomUnit

/-! # Forgetting the trivial coefficient of the canonical bundle -/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.StructureDual

namespace KT3.ResidueStalks
noncomputable section

variable {Z : Type} [TopologicalSpace Z] {B : Atlas Z} {n : ℕ}

/-- The dual of the structure sheaf is evaluated at 1, then the right
tensor unit is cancelled. -/
def canonicalIso (b : B.Pure n) : canonical b ≅ Tangent.omega b n :=
  (RankDescent.tensorSecond (X := B.object.space.toRingedSpace) (Tangent.omega b n)).mapIso
    (InternalHom.dualScalars B.object.space.toRingedSpace) ≪≫
    (Modules.tensorUnit B.object.space.toRingedSpace).app (Tangent.omega b n)

end
end KT3.ResidueStalks

#print axioms KT3.ResidueStalks.canonicalIso
