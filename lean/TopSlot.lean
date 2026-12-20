module

public import ANNS.ChapterIII.CanonicalBlade
public import ANNS.ChapterIII.LocalAnticommute
public import ANNS.ChapterIII.GradedLeibniz

/-! # A top form written with its antiholomorphic factors on the left -/

@[expose] public section
noncomputable section
open TopologicalSpace
open scoped Classical TensorProduct
namespace ANNS.ChapterIII.Bidegree.WithFrame.TopSlot
open ComplexTangent Positivity Connection TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
set_option maxRecDepth 5400

variable {n m p q : ℕ} {U : Opens (H n)} {V : Opens (H m)}

def dz (U : Opens (H n)) : Local U :=
  (1 : Scalar U) ⊗ₜ[ℂ] monomial (fullIndex n) (emptyIndex n)

theorem dz_degree (U : Opens (H n)) : dz U ∈ degree U n 0 := pure_mem _ _ _

def strip (q : ℕ) : Module.End ℂ (Local U) where
  toFun v := ∑ k : Index q n, readCoeff (fullIndex n) k v ⊗ₜ[ℂ] monomial (emptyIndex n) k
  map_add' u v := by simp only [map_add,add_tmul,Finset.sum_add_distrib]
  map_smul' c u := by simp only [map_smul,← smul_tmul',← Finset.smul_sum,RingHom.id_apply]

theorem strip_type (v : Local U) : strip q v ∈ degree U 0 q :=
  Submodule.sum_mem _ fun _ _ => pure_mem _ _ _

theorem strip_basic (a : Scalar U) (k : Index q n) :
    strip q (a ⊗ₜ[ℂ] monomial (fullIndex n) k) =
      a ⊗ₜ[ℂ] monomial (emptyIndex n) k := by
  simp [strip,ite_tmul]

theorem join_basic (a : Scalar U) (k : Index q n) :
    dz U * (a ⊗ₜ[ℂ] monomial (emptyIndex n) k) =
      a ⊗ₜ[ℂ] monomial (fullIndex n) k := by
  rw [dz,wedge_simple]
  simp only [monomial,word_zero,one_mul,mul_one]

theorem join_strip {v : Local U} (hv : v ∈ degree U n q) :
    dz U * strip q v = v := by
  refine form_induction (p := n) (q := q) (fun v : Local U => dz U * strip q v = v)
    ?_ (by rw [map_zero,mul_zero]) ?_ ?_ hv
  · intro a j k
    rw [FiberHodge.full_unique j,strip_basic,join_basic]
  · intro u v hu hv
    rw [map_add,mul_add,hu,hv]
  · intro c v h
    rw [map_smul,mul_smul_comm,h]

theorem strip_join {v : Local U} (hv : v ∈ degree U 0 q) :
    strip q (dz U * v) = v := by
  refine form_induction (p := 0) (q := q) (fun v : Local U => strip q (dz U * v) = v)
    ?_ (by rw [mul_zero,map_zero]) ?_ ?_ hv
  · intro a j k
    rw [empty_unique j,join_basic,strip_basic]
  · intro u v hu hv
    rw [mul_add,map_add,hu,hv]
  · intro c v h
    rw [mul_smul_comm,map_smul,h]

/-- In this order the differential acts on the free factor with no sign. -/
def unpack (q : ℕ) : Module.End ℂ (Local U) := ((-1:ℂ)^(n*q)) • strip q

theorem unpack_type (v : Local U) : unpack q v ∈ degree U 0 q :=
  Submodule.smul_mem _ _ (strip_type v)

theorem pack_unpack {v : Local U} (hv : v ∈ degree U n q) :
    unpack q v * dz U = v := by
  rw [unpack,LinearMap.smul_apply,smul_mul_assoc,wedge_comm (strip_type v) (dz_degree U),
    Nat.add_zero,Nat.zero_add,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]
  exact join_strip hv

theorem unpack_pack {v : Local U} (hv : v ∈ degree U 0 q) :
    unpack q (v * dz U) = v := by
  rw [unpack,LinearMap.smul_apply,wedge_comm hv (dz_degree U),Nat.add_zero,Nat.zero_add,
    map_smul,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]
  exact strip_join hv

end ANNS.ChapterIII.Bidegree.WithFrame.TopSlot
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.pack_unpack
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.TopSlot.unpack_pack
