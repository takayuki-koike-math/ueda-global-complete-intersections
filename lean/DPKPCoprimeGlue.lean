import DPKPCoprimeLocal

/-! # §2.1. Cancellation of a nonzero section and gluing the local quotients -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding AnalyticGeometry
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

open RankDescent (pureTensor pureTensor_res)
open CurveIndex
open QuotientCoherence (germAt)
namespace Cancel
variable {R : LocRingSpC} {M L N P : CurveIndex.Mod R} {U V : Opens R.space}
    (E : (Modules.tensor L).obj M ≅ N) (a : Framing M) (b : Framing L)

open LocalEquation
variable [PreconnectedSpace R.space] (m : IsComplexManifold R)
    (F : (Modules.tensor L).obj N ≅ P) (s t : sec L ⊤) (hs : s ≠ 0)

include a b m hs in
theorem unique_solution (z z' : sec M U)
    (e : mul E z (resM le_top s) = mul E z' (resM le_top s)) : z = z' := by
  apply Descent.sec_ext (frames E a b).total
  rintro ⟨i,j⟩
  let D := U ⊓ (a.family i ⊓ b.family j)
  have l : D ≤ U := inf_le_left
  have hi : D ≤ a.family i := inf_le_right.trans inf_le_left
  have hj : D ≤ b.family j := inf_le_right.trans inf_le_right
  have eq := congrArg (fun w => val ((frames E a b).frame (i,j)) (le_inf hi hj)
    (resM l w)) e
  rw [mul_res,mul_res,res_comp,read_mul E a b i j hi hj,read_mul E a b i j hi hj] at eq
  apply (Framing.coord (a.frame i) hi).injective
  change val (a.frame i) hi (resM l z) = val (a.frame i) hi (resM l z')
  apply TopCat.Presheaf.section_ext R.space.sheaf D
  intro x hx
  have he := congrArg (germAt R hx) eq
  rw [map_mul,map_mul,← Section.restrict (R := R) b s hj,germ_cut] at he
  have hn := Section.regular_val b s m hs j ⟨x,hj hx⟩
  apply sub_eq_zero.mp
  apply hn.2
  rw [sub_mul]
  exact sub_eq_zero.mpr he

include a m hs in
theorem global_solution
    (hc : ∀ x, IsRelPrime ((Section.equations (R := R) b s).germ x)
      ((Section.equations (R := R) b t).germ x))
    (u v : sec N ⊤) (he : mul F u t = mul F v s) :
    ∃ z : sec M ⊤, mul E z s = u := by
  choose W hw z hz using fun x => local_solution E a b F s t m x (hc x) u v he
  have cov : (⊤ : Opens R.space) ≤ iSup W := fun x _ => Opens.mem_iSup.mpr ⟨x,hw x⟩
  have hr (x : R.space) {V : Opens R.space} (h : V ≤ W x) :
      mul E (resM h (z x)) (resM le_top s) = resM le_top u := by
    have eq := congrArg (resM h) (hz x)
    rw [mul_res,res_comp,res_comp] at eq
    exact eq
  have hg : ∃ q : sec M ⊤, ∀ x, resM le_top q = z x := by
    refine (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{0}
      (Modules.ring R.space.toRingedSpace)).obj M) W ⊤ (fun _ => homOfLE le_top) cov z ?_).exists
    intro x y
    change resM (show W x ⊓ W y ≤ W x from inf_le_left) (z x) = resM inf_le_right (z y)
    exact unique_solution E a b m s hs _ _ ((hr x inf_le_left).trans (hr y inf_le_right).symm)
  obtain ⟨q,hq⟩ := hg
  refine ⟨q,TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{0}
    (Modules.ring R.space.toRingedSpace)).obj N) W ⊤ (fun _ => homOfLE le_top) cov _ _ ?_⟩
  intro x
  change resM (show W x ≤ ⊤ from le_top) (mul E q s) = resM le_top u
  rw [mul_res,hq,hz]

end Cancel

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Cancel.unique_solution
#print axioms KT3.CI.DP.Hilbert.Cancel.global_solution
