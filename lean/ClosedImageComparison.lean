import ClosedPushExact
import PushCohomology
import ImageComparison

/-! # Direct image along the embedding, with the actual cohomology comparison. -/
open CategoryTheory
open ANNS.ChapterII ANNS.ChapterIII.ComplexGeometry
open OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.ImageComparison
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
  (hi : ClosedEmbedding.Presentation i)

def equivalence (M : Serre.Coefficients A) (q : ℕ) :
    Serre.Group AX (direct i M) q ≃ₗ[ℂ] Serre.Group A M q :=
  LinearEquiv.ofBijective (comparison i M q) (comparison_bijective i M q
    (ClosedPush.bijective i.val.base (ClosedPush.exact i.val.base hi.closed) (forget M) q))

theorem apply_compare (M : Serre.Coefficients A) (q : ℕ) (u : Serre.Group AX (direct i M) q) :
    Underlying.compare M q (equivalence hi M q u) =
      raw i M q (Underlying.compare (direct i M) q u) :=
  (Underlying.compare M q).apply_symm_apply _

abbrev onCanonical {d : ℕ} (b : A.Pure d) (q : ℕ) :
    Serre.Group AX (ResidueStalks.image i b) q ≃ₗ[ℂ] Serre.Group A (StructureDual.canonical b) q :=
  equivalence hi _ q

end
end KT3.ImageComparison
#print axioms KT3.ImageComparison.equivalence
#print axioms KT3.ImageComparison.apply_compare
#print axioms KT3.ImageComparison.onCanonical
