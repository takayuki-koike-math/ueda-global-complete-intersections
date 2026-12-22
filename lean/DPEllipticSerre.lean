import ANNS.ChapterIII.SerreSheafDuality
import ANNS.ChapterIII.SerreMetricExistence
import ANNS.ChapterIII.LineBundleOperations

/-! # §5. Serre duality on a compact curve with trivial canonical line

A trivialization of Ω¹ removes the canonical factor from the Serre
coefficient sheaf. The metric used for duality is chosen on the curve.
-/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open AnalyticGeometry
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable (b : A.Pure 1) (L : HolBundle.Object A 1)

def elliptic_twist (e : Tangent.omega b 1 ≅ (Line.trivial A).sheaf) :
    Serre.twist b L.sheaf ≅ (Line.dual L).sheaf :=
  (Modules.tensor (InternalHom.dual L.sheaf)).mapIso (e ≪≫ ProductBundle.lineIso A) ≪≫
    HolBundle.swap _ _ ≪≫ (Modules.tensorUnit _).app (InternalHom.dual L.sheaf) ≪≫
    (Presentation.Dual.iso L.data).symm

variable [T2Space X] [CompactSpace X]

theorem elliptic_serre (hK : Nonempty (Tangent.omega b 1 ≅ (Line.trivial A).sheaf))
    (hz : Subsingleton (Serre.Group A (Line.dual L).sheaf 0)) :
    Subsingleton (Serre.Group A L.sheaf 1) := by
  obtain ⟨e⟩ := hK
  have h0 : Subsingleton (Serre.Group A (Serre.twist b L.sheaf) 0) := by
    constructor
    intro u v
    apply (Serre.Group.change (A := A) 0 (elliptic_twist b L e)).injective
    exact hz.elim _ _
  apply subsingleton_of_forall_eq 0
  intro u
  apply (Serre.induced (E := L) (Iso.refl L.sheaf) (Tangent.Hermitian.choose b)
    (Nat.add_zero 1)).injective
  rw [map_zero]
  ext x
  rw [h0.elim x 0,map_zero]
  rfl

end
end KT3.CI.DP
#print axioms KT3.CI.DP.elliptic_twist
#print axioms KT3.CI.DP.elliptic_serre
