import ANNS.ChapterI.EllipticHermitianBlocks
import ANNS.ChapterIII.ColumnCoordinates

/-! # Real chart Gram matrices in the order used by the Sobolev inner product -/
namespace KT3.FormBlocks
noncomputable section
open ANNS ANNS.EllipticLocal ANNS.CoordinatePDE
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle.Presentation Hodge Hodge.DisplayProbe Bidegree FiberHodge
open scoped ComplexConjugate

variable {t d s a b : ℕ} {F : Type} [AddCommGroup F] [Module ℂ F]
    (L : Fiber t →ₗ[ℂ] F) (G : F →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) (ρ : ℝ)

def block : Block t :=
  fun i j => (ρ : ℂ) * conj (G (L (Pi.basisFun ℂ (Fin t) i)) (L (Pi.basisFun ℂ (Fin t) j)))

theorem block_pair (x y : Fiber t) :
    gramPair (block L G ρ) x y = (ρ : ℂ) * G (L y) (L x) := by
  rw [frame_expansion L y,frame_expansion L x,map_sum G,LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [packMatrix_apply,block,map_smul,LinearMap.smul_apply,smul_eq_mul,
    map_mul,Complex.conj_ofReal,starRingEnd_self_apply,map_sum,Finset.sum_mul,
    map_smulₛₗ,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

def write (σ : Slot d s a b ≃ Fin t) :
    Fiber t →ₗ[ℂ] FiberHodge.Coeff d s where
  toFun v := vector (fun i => v (σ i))
  map_add' u v := by simp only [vector,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [vector,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,RingHom.id_apply]

theorem write_injective (σ : Slot d s a b ≃ Fin t) :
    Function.Injective (write σ) := by
  intro u v h
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  have he := congrArg (coord i) h
  change coord i (vector _) = coord i (vector _) at he
  rw [coord_vector,coord_vector] at he
  exact he

end
end KT3.FormBlocks
#print axioms KT3.FormBlocks.block_pair
#print axioms KT3.FormBlocks.write_injective
