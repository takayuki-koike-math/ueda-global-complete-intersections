module

public import ANNS.ChapterIII.KazamaPluriForms
public import ANNS.ChapterIII.EvaluateDc
public import ANNS.ChapterIII.FrameRealization

/-! # Reading the Dolbeault differential of an ordinary local scalar primitive

The pointwise Wirtinger derivatives give the complete local coefficient, including
when the complex dimension is zero. The expression agrees with the continuous
alternating form on the underlying real coordinate space.
-/

@[expose] public section
noncomputable section

namespace ANNS.ChapterIII.Kazama.Potentials

open TopologicalSpace Filter ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ScalarForms ScalarForms.Smooth Bidegree Bidegree.WithFrame
open scoped Topology Classical TensorProduct ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {U : Opens X}
    {v : Sections A U 0 0} {f : X → ℂ} (h : Represents v f)
    (a : (line A).Display) (ha : a.base ≤ U) {z : H a.dim} (hz : z ∈ a.domain)

include h hz in
theorem Represents.anti_column :
    Bidegree.evaluate a.domain z (coeff a ha (anti v)) =
      ∑ j : Fin a.dim, Wirtinger.Db (f ∘ a.e.symm) z (OneOne.e j) • basisGen .anti j := by
  let s := readZero v a ha
  have he : s.val =ᶠ[𝓝 z] f ∘ a.e.symm :=
    (a.domain.isOpen.eventually_mem hz).mono fun _ hw => h.read a ha hw
  rw [coeff_anti,← read_column]
  change Bidegree.evaluate a.domain z (onForms a.domain .anti (s ⊗ₜ[ℂ] 1)) = _
  simp only [onForms,derivative,derive_simple,map_sum,mul_one,evaluate_basic,partial_anti _ _ hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Wirtinger.Db
  rw [he.fderiv_eq]

private theorem anti_basis_real {n : ℕ} (j : Fin n) (w : H n) :
    Frame.realize 1 (basisGen .anti j) (fun _ => w) = conj (w j) := by
  let u := letter .anti (Pi.single j 1)
  have le : ExteriorAlgebra.ιMulti ℂ 1 (fun _ => u) = basisGen .anti j := by
    rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]
    rfl
  rw [← le,Frame.realize_apply,Frame.evaluate_det,Matrix.det_fin_one]
  change Frame.evalOne w (letter .anti (Pi.single j 1)) = _
  rw [Frame.anti]
  simp [dotProduct,Pi.single_apply]

include h hz in
theorem Represents.anti_real (w : H a.dim) :
    Frame.realize 1 (Bidegree.evaluate a.domain z (coeff a ha (anti v))) (fun _ => w) =
      Wirtinger.Db (f ∘ a.e.symm) z w := by
  rw [h.anti_column a ha hz]
  have h₀ := (directional_partials (readZero v a ha) hz w).2
  rw [show readZero v a ha ⊗ₜ[ℂ] (1 : Alg a.dim) = coeff a ha v from read_column v a ha,
    ← coeff_anti,h.anti_column a ha hz] at h₀
  have he : (readZero v a ha).val =ᶠ[𝓝 z] f ∘ a.e.symm :=
    (a.domain.isOpen.eventually_mem hz).mono fun _ hw => h.read a ha hw
  rw [show Wirtinger.Db (readZero v a ha).val z w = Wirtinger.Db (f ∘ a.e.symm) z w by
    unfold Wirtinger.Db; rw [he.fderiv_eq]] at h₀
  refine Eq.trans ?_ h₀
  simp only [map_sum,ContinuousAlternatingMap.sum_apply,map_smul,
    ContinuousAlternatingMap.smul_apply,anti_basis_real,realizeOne_anti]

include h in
theorem Represents.anti_eq_iff (u : Sections A U 0 1) :
    anti v = u ↔ ∀ (a : (line A).Display) (ha : a.base ≤ U) (z : H a.dim), z ∈ a.domain →
      Bidegree.evaluate a.domain z (coeff a ha u) =
        ∑ j : Fin a.dim, Wirtinger.Db (f ∘ a.e.symm) z (OneOne.e j) • basisGen .anti j := by
  constructor
  · rintro rfl a ha z hz
    exact h.anti_column a ha hz
  intro e
  apply coeff_ext
  intro a ha
  apply Bidegree.evaluate_ext
  exact fun z hz => (h.anti_column a ha hz).trans (e a ha z hz).symm

end ANNS.ChapterIII.Kazama.Potentials

#print axioms ANNS.ChapterIII.Kazama.Potentials.Represents.anti_column
#print axioms ANNS.ChapterIII.Kazama.Potentials.Represents.anti_real
#print axioms ANNS.ChapterIII.Kazama.Potentials.Represents.anti_eq_iff
