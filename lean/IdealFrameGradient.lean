import HypersurfaceGradient
import IdealDuality
import ANNS.ChapterII.RingedFrame

/-! # Equations read in local frames of the ideal of the embedding

The generator comes from the inclusion of the ideal sheaf. Its transition
function is the scalar change of ideal frames, in the direction from a to b.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry
open Descent Descent.Frame
open QuotientCoherence (germAt germAt_res)
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

namespace KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {i : A.object ⟶ AX.object} {U V T : Opens X} {x : X}

def eqn (a : Frame (sheaf i) U) : AX.Ring U := (vec a le_rfl 1).val

theorem eqn_mem (a : Frame (sheaf i) U) :
    eqn a ∈ (defining i).onOpen U := (vec a le_rfl 1).property

theorem eqn_res (a : Frame (sheaf i) U) (h : T ≤ U) :
    AX.object.space.presheaf.map (homOfLE h).op (eqn a) = (vec a h 1).val := by
  have e := vec_res a le_rfl h 1
  rw [map_one] at e
  exact congrArg (fun s : sec (sheaf i) T => s.val) e.symm

theorem eqn_multiple (a : Frame (sheaf i) U) (h : T ≤ U) (s : sec (sheaf i) T) :
    s.val = val a h s * AX.object.space.presheaf.map (homOfLE h).op (eqn a) := by
  rw [eqn_res]
  have he : s = val a h s • vec a h 1 := by
    rw [← map_smul,smul_eq_mul,mul_one,vec_val]
  exact congrArg (fun w : sec (sheaf i) T => w.val) he

theorem eqn_span (a : Frame (sheaf i) U) (hx : x ∈ U) :
    (defining i).atPoint x = Ideal.span {germAt AX.object hx (eqn a)} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨T,ht,s,hs,rfl⟩ := ((defining i).mem_atPoint z).mp hz
    have h : x ∈ U ⊓ T := ⟨hx,ht⟩
    let r : sec (sheaf i) (U ⊓ T) :=
      ⟨_,(defining i).res_mem (homOfLE (inf_le_right : U ⊓ T ≤ T)) hs⟩
    have e := congrArg (germAt AX.object h) (eqn_multiple a inf_le_left r)
    rw [map_mul,germAt_res,germAt_res] at e
    rw [Ideal.mem_span_singleton]
    exact ⟨_,e.trans (mul_comm _ _)⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact ((defining i).mem_atPoint _).mpr ⟨U,hx,eqn a,eqn_mem a,rfl⟩

theorem grad_ne (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (d+1)) (by' : A.Pure d) (y : Y)
    (hx : i.val.base y ∈ U) (a : Frame (sheaf i) U) :
    Adjunction.grad bx (i.val.base y) (Atlas.extend (eqn a)) (i.val.base y) ≠ 0 :=
  equation_grad hi bx by' y hx (eqn a) (eqn_span a hx)

theorem zero (y : Y) (hx : i.val.base y ∈ U) (a : Frame (sheaf i) U) :
    Atlas.extend (eqn a) (i.val.base y) = 0 := by
  have hv := (vanishing_iff (A := Set.range i.val.base) (R := AX.object)
    (U := U) (eqn a)).mp (eqn_mem a) ⟨_,hx⟩ ⟨y,rfl⟩
  exact (Atlas.extend_eq (eqn a) ⟨_,hx⟩).trans
    ((Atlas.value (eqn a) ⟨_,hx⟩).symm.trans hv)

theorem zero_eventually (y : Y) (hx : i.val.base y ∈ U) (a : Frame (sheaf i) U) :
    Atlas.extend (eqn a) ∘ i.val.base =ᶠ[𝓝 y] 0 := by
  let V := (Opens.map i.val.base).obj U
  filter_upwards [V.isOpen.mem_nhds (show y ∈ V from hx)] with z hz
  exact zero z hz a

theorem op_eq (a : Frame (sheaf i) U) (b : Frame (sheaf i) V)
    (hx : x ∈ U) (hy : x ∈ V) :
    Atlas.extend (eqn b) =ᶠ[𝓝 x]
      Atlas.extend (A := AX) (W := U ⊓ V) (coeff a b inf_le_left inf_le_right) *
        Atlas.extend (eqn a) := by
  let k : AX.Ring (U ⊓ V) := coeff a b inf_le_left inf_le_right
  have he : AX.object.space.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op (eqn b) =
      (show Sections AX.object.space (U ⊓ V) from k) *
        AX.object.space.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (eqn a) :=
    (eqn_res b inf_le_right).trans (eqn_multiple a inf_le_left (vec b inf_le_right 1))
  filter_upwards [(U ⊓ V).isOpen.mem_nhds (show x ∈ U ⊓ V from ⟨hx,hy⟩)] with z hz
  change Atlas.extend (eqn b) z = Atlas.extend k z * Atlas.extend (eqn a) z
  have h := congrArg (fun s : AX.Ring (U ⊓ V) => s.val ⟨z,hz⟩) he
  exact (Atlas.extend_eq (eqn b) ⟨z,hz.2⟩).trans
    (h.trans (congrArg₂ (·*·) (Atlas.extend_eq k ⟨z,hz⟩).symm
      (Atlas.extend_eq (eqn a) ⟨z,hz.1⟩).symm))

end
end KT3.IdealSequence
#print axioms KT3.IdealSequence.eqn_span
#print axioms KT3.IdealSequence.grad_ne
#print axioms KT3.IdealSequence.zero
#print axioms KT3.IdealSequence.zero_eventually
#print axioms KT3.IdealSequence.op_eq
