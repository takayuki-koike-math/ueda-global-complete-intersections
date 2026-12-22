import DPFlag
import CITransverse
import ANNS.ChapterIII.KodairaSectionSpace

/-! # §2.2. Multiplication by one section in the powers of the fundamental bundle -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding
open scoped Topology Classical TensorProduct
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation
open RankDescent (pureTensor)
variable {T : Stage}


def productSection (s : sec T.L.sheaf ⊤) (k : ℕ) (u : Global (Line.power T.L k)) :
    Global (Line.power T.L (k+1)) :=
  (Line.power T.L (k+1)).data.fromSheaf ⊤
    ((Tensor.iso (Line.power T.L k).data T.L.data).hom.val.app (op ⊤)
      (pureTensor (((Line.power T.L k).data.fromSheaf ⊤).symm u) s))

theorem productSection_value (s : sec T.L.sheaf ⊤) (k : ℕ)
    (u : Global (Line.power T.L k)) (x : T.X) :
    ev (Line.power T.L (k+1)) x (productSection s k u) =
      (ev (Line.power T.L k) x u ⊗ₜ[ℂ] sectionAt T.L s x) := by
  obtain ⟨u,rfl⟩ := ((Line.power T.L k).data.fromSheaf ⊤).surjective u
  rw [productSection,AddEquiv.symm_apply_apply]
  exact Tensor.iso_pure (Line.power T.L k).data T.L.data u s ⟨x,trivial⟩

def times (s : sec T.L.sheaf ⊤) (k : ℕ) :
    Global (Line.power T.L k) →ₗ[ℂ] Global (Line.power T.L (k+1)) where
  toFun := productSection s k
  map_add' u v := by
    apply Subtype.ext
    funext y
    change ev (Line.power T.L (k+1)) y.val (productSection s k (u+v)) =
      ev (Line.power T.L (k+1)) y.val (productSection s k u + productSection s k v)
    rw [map_add,productSection_value,productSection_value,productSection_value,
      map_add,TensorProduct.add_tmul]
  map_smul' c u := by
    apply Subtype.ext
    funext y
    change ev (Line.power T.L (k+1)) y.val (productSection s k (c • u)) =
      ev (Line.power T.L (k+1)) y.val (c • productSection s k u)
    rw [map_smul,productSection_value,productSection_value,map_smul,TensorProduct.smul_tmul']

theorem times_value (s : sec T.L.sheaf ⊤) (k : ℕ)
    (u : Global (Line.power T.L k)) (x : T.X) :
    ev (Line.power T.L (k+1)) x (times s k u) =
      (ev (Line.power T.L k) x u ⊗ₜ[ℂ] sectionAt T.L s x) :=
  productSection_value s k u x

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.productSection
#print axioms KT3.CI.DP.Hilbert.productSection_value
#print axioms KT3.CI.DP.Hilbert.times
#print axioms KT3.CI.DP.Hilbert.times_value
