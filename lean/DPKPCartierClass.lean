import DPKPEffectiveSections
import IdealSequence
import ANNS.ChapterIII.DivisorBundle
import ANNS.ChapterIII.DivisorIdealMembership

/-! # §2.1. Effective Cartier divisors and the trivial class -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding Cartier Cartier.Twist LocalEquation Fractions

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [ConnectedSpace T.X]

omit [T2Space T.X] [CompactSpace T.X] in
private theorem const_one_ne_zero : (1 : T.A.Ring ⊤) ≠ 0 := by
  let p : (⊤ : Opens T.X) := ⟨Classical.arbitrary T.X,True.intro⟩
  intro he
  have h := congrArg (T.A.object.value p) he
  rw [map_one,map_zero] at h
  exact one_ne_zero h

variable (D : Cartier.Divisor T.A.object) (hD : Cartier.Effective D)
include hD

/-- The canonical section of an effective divisor is the meromorphic
function one, so its holomorphic section space is nonzero. -/
theorem effective_hZero : 0 < CurveIndex.hZero T.A.object (Cartier.Twist.pic D) := by
  let L := bundle T.A D
  let e := sectionIso D
  let t : sec (Twist.sheaf D) ⊤ := Twist.canonical hD
  have ht : t ≠ 0 := by
    intro ht
    have hz : (1 : M T.A.object ⊤) = 0 := congrArg (fun u : Twist.O D ⊤ => u.val) ht
    apply const_one_ne_zero (T := T)
    apply incl_injective T.A.object ⊤
    rwa [map_one,map_zero]
  have hu : L.data.fromSheaf ⊤ (e.hom.val.app (op ⊤) t) ≠ 0 := by
    intro hz
    have hv := (L.data.fromSheaf ⊤).injective (hz.trans (map_zero _).symm)
    have eq : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) t) = t := by
      change (e.hom ≫ e.inv).val.app (op ⊤) t = t
      rw [Iso.hom_inv_id]
      rfl
    rw [hv,map_zero] at eq
    exact ht eq.symm
  let _ := finite_global L
  have : Nontrivial (Global L) := ⟨_,_,hu⟩
  rw [← bundle_class D, CurveIndex.sections_dimension]
  exact Module.finrank_pos

variable [SecondCountableTopology T.X]

/-- A trivial inverse twist admits a nonzero global section. Since this is
a global function in the ideal of the divisor, constancy forces the ideal
to contain one. -/
theorem effective_trivial (h : Cartier.Twist.pic D = 0) : D = 1 := by
  have hi : lineClass _ (unit_invertible (InternalHom.space T.A.functions)) = pic D⁻¹ := by
    rw [unit_class,pic_inv,h,neg_zero]
  obtain ⟨e⟩ := (class_eq_iff (unit_invertible _) (Twist.rank D⁻¹)).mp hi
  let s : Twist.O D⁻¹ ⊤ := e.hom.val.app (op ⊤) (1 : T.A.Ring ⊤)
  have hs : s ≠ 0 := by
    intro hz
    have eq : e.inv.val.app (op ⊤) s = (1 : T.A.Ring ⊤) := by
      change (e.hom ≫ e.inv).val.app (op ⊤) (1 : T.A.Ring ⊤) = _
      rw [Iso.hom_inv_id]
      rfl
    rw [hz,map_zero] at eq
    exact const_one_ne_zero (T := T) eq.symm
  obtain ⟨a,ha,he⟩ := negative_iff hD s.val |>.mp s.property
  obtain ⟨z,hz⟩ := KT3.IdealSequence.scalar (A := T.A) a
  have hn : z ≠ 0 := by
    intro h0
    rw [← hz,h0,map_zero,map_zero] at he
    exact hs (Subtype.ext he.symm)
  have hu : IsUnit a := hz ▸ (isUnit_iff_ne_zero.mpr hn).map T.A.object.scalar
  have hj : (ideal hD).onOpen ⊤ = ⊤ := Ideal.eq_top_of_isUnit_mem _ ha hu
  have h' : Cartier.Effective D⁻¹ := by
    apply allows_one.mp
    apply (negative_iff hD _).mpr
    exact ⟨1,by rw [hj]; trivial,map_one _⟩
  have h₁ := (effective_compare T.A.manifold D).mp hD
  have h₂ := (effective_compare T.A.manifold D⁻¹).mp h'
  rw [toWeil_inv] at h₂
  apply toWeil_injective T.A.manifold
  rw [toWeil_one]
  refine Weil.ext fun P => le_antisymm ?_ (h₁ P)
  exact neg_nonneg.mp (h₂ P)

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.effective_hZero
#print axioms KT3.CI.DP.Hilbert.effective_trivial
