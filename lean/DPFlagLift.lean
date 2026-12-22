import DPFlag
import CLPTBundleFrame
import CLPTRootSection

/-! # §5. Lifting a nowhere zero section up the flag

The nonvanishing assertion is checked on actual fibers. A morphism
to a direct image sends any section vanishing at i(y) to one vanishing
at y, by local linearity and evaluation of pulled-back functions.
-/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open CLPT.BundleFrame

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {L : HolBundle.Object AX 1} {N : HolBundle.Object A 1}
    {i : A.object ⟶ AX.object} {x : X} {U : Opens X}

def ev (L : HolBundle.Object AX 1) (s : sec L.sheaf ⊤) (x : X) : L.V x :=
  L.data.predicate.ev s ⟨x,trivial⟩

theorem ev_eq (s : sec L.sheaf ⊤) (e : Frame L.sheaf U) (hx : x ∈ U) :
    ev L s x = components (fun _ : Fin 1 => s) e x 0 • atPoint L e hx := by
  rw [components_val _ e le_rfl (⟨x,hx⟩ : U)]
  exact span L e le_rfl (resM le_top s) ⟨x,hx⟩

theorem ev_ne (s : sec L.sheaf ⊤) (e : Frame L.sheaf U) (hx : x ∈ U) :
    ev L s x ≠ 0 ↔ components (fun _ : Fin 1 => s) e x 0 ≠ 0 := by
  rw [ev_eq s e hx]
  constructor
  · intro h hz
    exact h (by rw [hz,zero_smul])
  exact fun h => smul_ne_zero h (atPoint_ne L e hx)

theorem restrict_zero (f : L.sheaf ⟶ ImageComparison.direct i N.sheaf)
    (s : sec L.sheaf ⊤) (p : Y) (hz : ev L s (i.val.base p) = 0) :
    ev N (f.val.app (op ⊤) s) p = 0 := by
  obtain ⟨U,hx,⟨e⟩⟩ := slice_frame L.rank (i.val.base p)
  let V := (Opens.map i.val.base).obj U
  let y : V := ⟨p,hx⟩
  let x : U := ⟨i.val.base p,hx⟩
  let a := val e le_rfl (resM le_top s)
  let t := vec e le_rfl 1
  have ha : AX.object.value x a = 0 := by
    rw [← components_val (fun _ : Fin 1 => s) e le_rfl x 0]
    exact not_ne_iff.mp (mt (ev_ne s e hx).mpr (not_ne_iff.mpr hz))
  have hs : resM (M := L.sheaf) (le_top : U ≤ ⊤) s = a • t := by
    unfold t a
    rw [← map_smul,smul_eq_mul,mul_one,vec_val]
  have hf : resM (M := N.sheaf) (le_top : V ≤ ⊤) (f.val.app (op ⊤) s) =
      (i.val.c.app (op U) a) • (show sec N.sheaf V from f.val.app (op U) t) := by
    have he := PresheafOfModules.naturality_apply f.val (homOfLE (le_top : U ≤ ⊤)).op s
    change f.val.app (op U) (resM le_top s) = _ at he
    rw [hs,map_smul] at he
    exact he.symm
  have hb := (LocRingSpC.remark_3_95 i (V := U) y a).trans ha
  change N.data.predicate.ev (resM (M := N.sheaf) (le_top : V ≤ ⊤)
    (f.val.app (op ⊤) s)) y = 0
  rw [hf]
  rw [Atlas.value] at hb
  change (i.val.c.app (op U) a).val y •
    N.data.predicate.ev (show sec N.sheaf V from f.val.app (op U) t) y = 0
  rw [hb,zero_smul]

theorem one_of_trivial (ht : Isomorphic L (Line.trivial AX)) :
    ∃ t : sec L.sheaf ⊤, ∀ x, ev L t x ≠ 0 := by
  obtain ⟨e⟩ := (isomorphic_iff _ _).mp ht
  let c : Frame L.sheaf ⊤ := move (e ≪≫ ProductBundle.lineIso AX) (Iso.refl _)
  let s := vec c le_rfl 1
  refine ⟨s,fun x => (ev_ne s c (show x ∈ (⊤ : Opens X) from trivial)).mpr ?_⟩
  let z : (⊤ : Opens X) := ⟨x,trivial⟩
  rw [components_val _ c le_rfl z 0]
  change AX.object.value z (val c le_rfl (vec c le_rfl 1)) ≠ 0
  rw [val_vec,map_one]
  exact one_ne_zero

namespace Flag

variable {n : ℕ} (F : Flag n)

/-- The inclusion of the elliptic curve into an intermediate stage. -/
def inclusion : (k : ℕ) → k ≤ n → ((F.level 0).A.object ⟶ (F.level k).A.object)
  | 0, _ => 𝟙 _
  | k+1, h => inclusion k (Nat.le_of_succ_le h) ≫ (F.step k h).i

/-- The restriction all the way to the curve. -/
def trace (a : ℕ) : (k : ℕ) → k ≤ n → (F.level k).Global (a+1) → (F.level 0).Global (a+1)
  | 0, _, s => s
  | k+1, h, s => trace a k (Nat.le_of_succ_le h) ((F.step k h).trace a s)

theorem lift {a : ℕ} (b : F.Boundary (a+1)) (k : ℕ) (hk : k ≤ n) :
    Function.Surjective (F.trace a k hk) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => exact (ih (Nat.le_of_succ_le hk)).comp (F.surjective b k hk)

theorem trace_zero (a k : ℕ) (hk : k ≤ n) (s : (F.level k).Global (a+1))
    (p : (F.level 0).X)
    (hz : ev (Line.power (F.level k).L (a+1)) s ((F.inclusion k hk).val.base p) = 0) :
    ev (Line.power (F.level 0).L (a+1)) (F.trace a k hk s) p = 0 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    exact ih (Nat.le_of_succ_le hk) ((F.step k hk).trace a s)
      (restrict_zero (N := Line.power (F.level k).L (a+1))
        (L := Line.power (F.level (k+1)).L (a+1)) ((F.step k hk).restrict a) s
        ((F.inclusion k (Nat.le_of_succ_le hk)).val.base p) hz)

theorem section_ne {ℓ : ℕ} (hℓ : 0 < ℓ) (b : F.Boundary ℓ)
    (ht : Isomorphic (Line.power (F.level 0).L ℓ) (Line.trivial (F.level 0).A)) :
    ∃ s : (F.level n).Global ℓ, ∀ p : (F.level 0).X,
      ev (Line.power (F.level n).L ℓ) s ((F.inclusion n le_rfl).val.base p) ≠ 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  obtain ⟨t,ht⟩ := one_of_trivial ht
  obtain ⟨s,rfl⟩ := F.lift b n le_rfl t
  exact ⟨s,fun p hz => ht p (F.trace_zero a n le_rfl s p hz)⟩

end Flag

end
end KT3.CI.DP

#print axioms KT3.CI.DP.ev_eq
#print axioms KT3.CI.DP.ev_ne
#print axioms KT3.CI.DP.restrict_zero
#print axioms KT3.CI.DP.one_of_trivial
#print axioms KT3.CI.DP.Flag.lift
#print axioms KT3.CI.DP.Flag.trace_zero
#print axioms KT3.CI.DP.Flag.section_ne
