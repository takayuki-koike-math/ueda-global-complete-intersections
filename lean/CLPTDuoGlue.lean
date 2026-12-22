import CLPTDuo

/-! # Gluing smooth changes of frame for line-valued forms -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open KT3.CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 65536
namespace KT3.CI.CLPT
noncomputable section
variable {X : TopCat.{0}} {AX : Atlas X} {E L : HolBundle.Object AX 1}
    {J : Type} {W : J → Opens X} {j k : J} {x : X}

variable {n p : ℕ}

namespace Duo

variable {O : Opens X} (D : Duo E L O) {g : X → ℂ} (sm : D.Smooth g)
    (u : (dualPresentation E).Form ⊤ n p)

/-- Multiply the column in the first frame by the smooth factor, with the
    resulting column read in the second frame on the same chart. -/
def moved : Column D.right.domain 1 :=
  fun i => scalar _ (D.col sm) * (u.val ⟨D.left,le_top⟩ i)

theorem moved_degree : TypedColumn n p (D.moved sm u) := by
  intro i
  have he := wedge_degree (scalar_degree (D.col sm)) (u.property.2 D.left le_top i)
  rw [Nat.zero_add,Nat.zero_add] at he
  exact he

def piece : (dualPresentation L).Form O n p :=
  ⟨(D.right.fromColumn (D.moved sm u)).val, (D.right.fromColumn (D.moved sm u)).property,
    fun b h => b.transform_degree D.right h (v := D.moved sm u) (D.moved_degree sm u)⟩

theorem piece_at (hx : x ∈ O) :
    Form.point (D.piece sm u) D.right x 0 = g x • Form.point u D.left x 0 := by
  have he : (D.piece sm u).val ⟨D.right,le_rfl⟩ = D.moved sm u :=
    D.right.fromColumn_apply _
  rw [Form.point_eq _ D.right le_rfl hx,he,Form.point_eq _ D.left le_top hx]
  change Bidegree.evaluate D.left.domain (D.left.e x)
    (scalar D.left.domain (D.col sm) * u.val ⟨D.left,le_top⟩ 0) = _
  rw [wedge_eval,scalar_eval,smul_mul_assoc,one_mul]
  exact congrArg (fun z : ℂ => z • D.left.atPoint x (u.val ⟨D.left,le_top⟩) 0) (D.col_eq sm hx)

end Duo

variable (D : ∀ j, Duo E L (W j)) (cov : iSup W = ⊤)

/-- Equality in a single frame at a point implies equality in every frame there. -/
theorem point_eq_of_right {O P : Opens X} {v : (dualPresentation L).Form O n p}
    {w : (dualPresentation L).Form P n p} (b : (dualPresentation L).Display)
    (hx : x ∈ b.base) (hv : x ∈ O) (hw : x ∈ P)
    (h : Form.point v b x 0 = Form.point w b x 0)
    (a : (dualPresentation L).Display) (ha : x ∈ a.base) (i : Fin 1) :
    Form.point v a x i = Form.point w a x i := by
  rw [Form.point_change v a b ha hx hv, Form.point_change w a b ha hx hw]
  exact Finset.sum_congr rfl fun j _ => by rw [Subsingleton.elim j 0,h]

include cov in
theorem right_ext {v w : (dualPresentation L).Form ⊤ n p}
    (he : ∀ j x, x ∈ W j → Form.point v (D j).right x 0 = Form.point w (D j).right x 0) :
    v = w := by
  apply Form.point_ext
  intro a x ha ht i
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup W by rw [cov]; exact ht)
  exact point_eq_of_right (D j).right hj ht ht (he j x hj) a ha i

variable {g : J → X → ℂ} (h : Compatible D g) (sm : ∀ j, (D j).Smooth (g j))
    (u : (dualPresentation E).Form ⊤ n p)

include h in
theorem moved_change (hj : x ∈ W j) (hk : x ∈ W k) :
    Form.point ((D j).piece (sm j) u) (D j).right x 0 =
      Form.point ((D k).piece (sm k) u) (D j).right x 0 := by
  rw [Duo.piece_at _ _ _ hj,
    Form.point_change u (D j).left (D k).left hj hk (show x ∈ (⊤ : Opens X) from trivial),
    Form.point_change _ (D j).right (D k).right hj hk hk]
  simp only [Fin.sum_univ_one,Duo.piece_at _ _ _ hk,map_smul,smul_smul,h j k x hj hk]
  rfl

include h in
theorem piece_agree : Form.Agrees W (fun j => (D j).piece (sm j) u) := by
  intro j k
  apply Form.point_ext
  intro a x ha ht i
  rw [Form.point_restrict _ a inf_le_left ha ht,Form.point_restrict _ a inf_le_right ha ht]
  exact point_eq_of_right (D j).right ht.1 ht.1 ht.2 (moved_change D h sm u ht.1 ht.2) a ha i

include h cov sm in
theorem exists_rel : ∃ v, Rel D g u v := by
  obtain ⟨v,hv,_⟩ := Form.glue W _ (piece_agree D h sm u)
  refine ⟨(dualPresentation L).restrictForm n p cov.ge v,?_⟩
  intro j x hx
  rw [Form.point_restrict _ _ cov.ge hx (show x ∈ (⊤ : Opens X) from trivial),
    ← Form.point_restrict v (D j).right (le_iSup W j) hx hx,hv j]
  exact (D j).piece_at (sm j) u hx

end
end KT3.CI.CLPT

#print axioms KT3.CI.CLPT.Duo.moved_degree
#print axioms KT3.CI.CLPT.Duo.piece_at
#print axioms KT3.CI.CLPT.point_eq_of_right
#print axioms KT3.CI.CLPT.right_ext
#print axioms KT3.CI.CLPT.moved_change
#print axioms KT3.CI.CLPT.piece_agree
#print axioms KT3.CI.CLPT.exists_rel
