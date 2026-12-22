import CLPTMono
import CLPTLiftDivisor
import JetOrder
import ExteriorEquation

/-! # The local image of the inclusion on and off the hypersurface -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry KT3.IdealSequence
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section

open HolBundle AnalyticGeometry KT3.LaurentFamily
open Filter
open scoped Topology
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {F : Modules.Mod AX.object.space.toRingedSpace} {U V T : Opens X} {x : X}

theorem value_restricted (h : T ≤ U) (z : T) (s : AX.Ring U) :
    AX.object.value (U := T) z (resR (X := AX.object.space.toRingedSpace) h s) =
      Atlas.extend s z.val := by
  let y : U := ⟨z.val,h z.property⟩
  exact (AX.object.value_res h s z).trans ((Atlas.value s y).trans (Atlas.extend_eq s y).symm)

theorem inclusion_off (hi : ClosedEmbedding.Presentation i)
    (hI : Modules.Invertible (sheaf i)) (hF : Modules.Invertible F) (d : ℕ) :
    OntoOff (inclusion hI.finite F d) (Set.range i.val.base) := by
  intro x ho T ht s
  obtain ⟨U,e,b,hu⟩ := joint_frames hI hF x
  let D : Opens X := ⟨(Set.range i.val.base)ᶜ,hi.closed.isClosed_range.isOpen_compl⟩
  let W := T ⊓ U ⊓ D
  have k : W ≤ T := inf_le_left.trans inf_le_left
  have h : W ≤ U := inf_le_left.trans inf_le_right
  let r : AX.Ring W := resR (X := AX.object.space.toRingedSpace) h (eqn b)
  have hr : IsUnit r := by
    apply (Atlas.isUnit_iff (A := AX) (U := W) r).mpr
    intro z
    exact ne_of_eq_of_ne ((Atlas.value r z).symm.trans (value_restricted h z (eqn b)))
      (eqn_ne hi b (h z.property) z.property.2)
  obtain ⟨v,hv⟩ := (inclusion_image hI.finite e b d h (resM k s)).mpr (hr.pow (d+1)).dvd
  exact ⟨W,k,v,⟨⟨ht,hu⟩,ho⟩,hv⟩

theorem inclusion_zero (hI : Modules.FiniteLocallyFree (sheaf i))
    (e : Frame F U) (b : Frame (sheaf i) U) (d : ℕ) (h : T ≤ U)
    (p : Y) (hp : i.val.base p ∈ T) (s : sec (K F (sheaf i)) T) :
    AX.object.value (U := T) ⟨i.val.base p,hp⟩ (val (PoleTensor.frame hI e b d) h
      ((inclusion hI F d).val.app (op T) s)) = 0 := by
  rw [inclusion_val,map_mul,map_pow,value_restricted,IdealSequence.zero p (h hp) b,
    zero_pow (Nat.succ_ne_zero _),zero_mul]

def read {M : Modules.Mod AX.object.space.toRingedSpace} (e : Frame M U) (s : sec M U) :
    X → ℂ := Atlas.extend (A := AX) (W := U) (val e le_rfl s)

theorem read_sub {M : Modules.Mod AX.object.space.toRingedSpace}
    (e : Frame M U) (f : Frame M V) (s : sec M U) (t : sec M V)
    (h : T ≤ U) (k : T ≤ V) (z : T) :
    AX.object.value (U := T) z (val e h (resM h s - resM k t)) =
      read e s z.val - ratio e f z.val * read f t z.val := by
  rw [map_sub,map_sub,val_res e le_rfl h s,Framing.val_change e f h k,
    val_res f le_rfl k t,map_mul,ratio_on e f h k z]
  exact congrArg₂ (· - ·) (value_restricted h z (val e le_rfl s))
    (congrArg (_ * ·) (value_restricted k z (val f le_rfl t)))

theorem inclusion_of_order (hI : Modules.FiniteLocallyFree (sheaf i))
    (e : Frame F U) (b : Frame (sheaf i) U) (d : ℕ)
    (c' : Frame (PoleTensor.twist F (sheaf i) d) V)
    (s : sec (PoleTensor.twist F (sheaf i) d) U) (t : sec (PoleTensor.twist F (sheaf i) d) V)
    (hu : x ∈ U) (hv : x ∈ V)
    (ho : Jet.Order AX x (Atlas.extend (eqn b)) (d+1)
      (fun z => read (PoleTensor.frame hI e b d) s z -
        ratio (PoleTensor.frame hI e b d) c' z * read c' t z)) :
    ∃ (T : Opens X) (h : T ≤ U) (k : T ≤ V) (v : sec (K F (sheaf i)) T),
      x ∈ T ∧ (inclusion hI F d).val.app (op T) v = resM h s - resM k t := by
  obtain ⟨g,hg,he⟩ := ho
  obtain ⟨B,hB,hopen,hx⟩ := mem_nhds_iff.mp
    (((U ⊓ V).isOpen.eventually_mem (show x ∈ U ⊓ V from ⟨hu,hv⟩)).and (hg.near.and he))
  let T : Opens X := ⟨B,hopen⟩
  have h : T ≤ U := fun _ hz => (hB hz).1.1
  have k : T ≤ V := fun _ hz => (hB hz).1.2
  let r : R AX.object.space.toRingedSpace T := AX.ofGood T g (fun _ hz => (hB hz).2.1)
  let c := PoleTensor.frame hI e b d
  let a := val c h (resM h s - resM k t)
  let w := resR (X := AX.object.space.toRingedSpace) h (eqn b)
  have ha : a = w^(d+1) * r := by
    apply Subtype.ext
    funext z
    have h1 : AX.object.value z a = AX.object.value z (w^(d+1) * r) := by
      rw [map_mul,map_pow]
      exact (read_sub c c' s t h k z).trans (((hB z.property).2.2).trans
        (congrArg₂ (· * ·) (congrArg (· ^ (d+1)) (value_restricted h z (eqn b)).symm)
          (Atlas.value (A := AX) (W := T) r z).symm))
    exact (Atlas.value (A := AX) (W := T) a z).symm.trans (h1.trans
      (Atlas.value (A := AX) (W := T) (w^(d+1)*r) z))
  obtain ⟨v,hs⟩ := (inclusion_image hI e b d h (resM h s - resM k t)).mpr ⟨r,ha⟩
  exact ⟨T,h,k,v,hx,hs⟩

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.value_restricted
#print axioms KT3.CI.CLPT.inclusion_off
#print axioms KT3.CI.CLPT.inclusion_zero
#print axioms KT3.CI.CLPT.read_sub
#print axioms KT3.CI.CLPT.inclusion_of_order
