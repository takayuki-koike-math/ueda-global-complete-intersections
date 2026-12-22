import DPKPCoprimeFrame

/-! # §2.2. Germwise division for two relatively prime equations -/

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
variable (F : (Modules.tensor L).obj N ≅ P) (s t : sec L ⊤)

theorem equation_germ {x : R.space} (hx : x ∈ U)
    (h : U ≤ b.family (Section.covers (R := R) b x).choose) :
    germAt R hx (val (b.frame _) h (resM le_top s)) =
      (Section.equations (R := R) b s).germ x := by
  rw [← Section.restrict (R := R) b s h,germ_cut]
  rfl

include a in
theorem local_solution (m : IsComplexManifold R) (x : R.space)
    (hc : IsRelPrime ((Section.equations (R := R) b s).germ x)
      ((Section.equations (R := R) b t).germ x))
    (u v : sec N ⊤) (he : mul F u t = mul F v s) :
    ∃ W : Opens R.space, x ∈ W ∧ ∃ z : sec M W,
      mul E z (resM le_top s) = resM le_top u := by
  obtain ⟨_,hd,hf⟩ := (corollary_2_5 m).2 x
  obtain ⟨i,hi⟩ := Section.covers (R := R) a x
  let j := (Section.covers (R := R) b x).choose
  let W := a.family i ⊓ b.family j
  let d := frames E a b
  have hx : x ∈ W := ⟨hi,(Section.covers (R := R) b x).choose_spec⟩
  have hw : W ≤ d.family (i,j) := le_rfl
  have hj : W ≤ b.family j := inf_le_right
  have eq := congrArg (fun w => val ((frames F d b).frame ((i,j),j)) (le_inf hw hj)
    (resM le_top w)) he
  rw [mul_res,mul_res,read_mul F d b (i,j) j hw hj,read_mul F d b (i,j) j hw hj] at eq
  have hg := congrArg (germAt R hx) eq
  rw [map_mul,map_mul] at hg
  have hr : IsRelPrime (germAt R hx (val (b.frame j) hj (resM le_top s)))
      (germAt R hx (val (b.frame j) hj (resM le_top t))) := by
    rw [equation_germ b s hx hj,equation_germ b t hx hj]
    exact hc
  have hdiv : germAt R hx (val (b.frame j) hj (resM le_top s)) ∣
      germAt R hx (val (d.frame (i,j)) hw (resM le_top u)) :=
    hr.dvd_of_dvd_mul_right (by rw [hg]; exact dvd_mul_left _ _)
  obtain ⟨V,l,r,hv,w,hw'⟩ := local_division hx hx hdiv
  refine ⟨V,hv,vec (a.frame i) (l.trans inf_le_left) w,?_⟩
  apply (Framing.coord (d.frame (i,j)) (l.trans hw)).injective
  change val (d.frame (i,j)) (l.trans hw) _ = val (d.frame (i,j)) (l.trans hw) _
  rw [read_mul E a b i j (l.trans inf_le_left) (l.trans hj),val_vec,mul_comm]
  change resR r (val (d.frame (i,j)) hw (resM le_top u)) =
    resR l (val (b.frame j) hj (resM le_top s)) * w at hw'
  rw [← val_res,← val_res,res_comp,res_comp] at hw'
  exact hw'.symm

end Cancel

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Cancel.equation_germ
#print axioms KT3.CI.DP.Hilbert.Cancel.local_solution
