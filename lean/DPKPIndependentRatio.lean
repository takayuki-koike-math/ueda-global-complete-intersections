import DPKPCoprimeLocal

/-! # §2.1. Equality of two zero divisors gives a global function relating the sections -/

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
open LocalEquation
namespace Cancel
variable {R : LocRingSpC} {M : CurveIndex.Mod R} {U : Opens R.space}
    (c : Framing M) (s t : sec M ⊤) [PreconnectedSpace R.space]
    (m : IsComplexManifold R) (hs : s ≠ 0) (ht : t ≠ 0)

theorem local_ratio (he : Section.divisor (R := R) c s m hs = Section.divisor c t m ht)
    (x : R.space) :
    ∃ W : Opens R.space, x ∈ W ∧ ∃ f : Sections R.space W,
      f • resM (show W ≤ ⊤ from le_top) s = resM (show W ≤ ⊤ from le_top) t := by
  have hd := ((Cartier.same_positive (Section.regular c s m hs x)
    (Section.regular c t m ht x)).mp (congrArg (Cartier.value R x) he)).dvd
  let i := (Section.covers (R := R) c x).choose
  have hx : x ∈ c.family i := (Section.covers (R := R) c x).choose_spec
  change germAt R hx (Section.localValue c s i) ∣ germAt R hx (Section.localValue c t i) at hd
  obtain ⟨W,l,r,hw,f,hf⟩ := local_division hx hx hd
  refine ⟨W,hw,f,?_⟩
  apply (Framing.coord (c.frame i) l).injective
  change val (c.frame i) l (f • resM le_top s) = val (c.frame i) l (resM le_top t)
  rw [map_smul,smul_eq_mul,mul_comm,← Section.restrict (R := R) c s l,
    ← Section.restrict (R := R) c t l]
  exact hf.symm

include c m hs in
theorem ratio_unique (f g : Sections R.space U)
    (he : f • resM (show U ≤ ⊤ from le_top) s = g • resM (show U ≤ ⊤ from le_top) s) : f = g := by
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro x hx
  obtain ⟨i,hi⟩ := Section.covers (R := R) c x
  let V := U ⊓ c.family i
  have h : V ≤ U := inf_le_left
  have j : V ≤ c.family i := inf_le_right
  have hv : x ∈ V := ⟨hx,hi⟩
  have eq := congrArg (fun w => val (c.frame i) j (resM h w)) he
  rw [res_smul,res_smul,res_comp,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  have e := congrArg (germAt R hv) eq
  rw [map_mul,map_mul,← Section.restrict (R := R) c s j,germ_cut] at e
  have hn := Section.regular_val c s m hs i ⟨x,hi⟩
  apply sub_eq_zero.mp
  apply hn.2
  rw [sub_mul]
  apply sub_eq_zero.mpr
  change germAt R hv (cut h f) * _ = germAt R hv (cut h g) * _ at e
  rw [germ_cut,germ_cut] at e
  exact e

theorem global_ratio (he : Section.divisor (R := R) c s m hs = Section.divisor c t m ht) :
    ∃ f : Sections R.space ⊤, f • s = t := by
  choose W hw f hf using local_ratio c s t m hs ht he
  have cov : (⊤ : Opens R.space) ≤ iSup W := fun x _ => Opens.mem_iSup.mpr ⟨x,hw x⟩
  have hr (x : R.space) {V : Opens R.space} (h : V ≤ W x) :
      cut h (f x) • resM (show V ≤ ⊤ from le_top) s = resM (show V ≤ ⊤ from le_top) t := by
    have eq := congrArg (resM h) (hf x)
    rw [res_smul,res_comp,res_comp] at eq
    exact eq
  have hc : TopCat.Presheaf.IsCompatible R.space.presheaf W f := by
    intro x y
    change cut (show W x ⊓ W y ≤ W x from inf_le_left) (f x) = cut inf_le_right (f y)
    exact ratio_unique c s m hs _ _ ((hr x inf_le_left).trans (hr y inf_le_right).symm)
  obtain ⟨g,hg,_⟩ := R.space.sheaf.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top) cov f hc
  refine ⟨g,TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{0}
    (Modules.ring R.space.toRingedSpace)).obj M) W ⊤ (fun _ => homOfLE le_top) cov _ _ ?_⟩
  intro x
  have e : resR (X := R.space.toRingedSpace) (show W x ≤ ⊤ from le_top) g = f x := hg x
  change resM (show W x ≤ ⊤ from le_top) (g • s) = resM le_top t
  rw [res_smul,e,hf]

end Cancel

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Cancel.local_ratio
#print axioms KT3.CI.DP.Hilbert.Cancel.ratio_unique
#print axioms KT3.CI.DP.Hilbert.Cancel.global_ratio
