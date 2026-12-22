import DPFlag
import CLPTMono
import CLPTLift
import SliceIdealLine

/-! # §5. The kernel and local images of restriction to a flag divisor -/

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

namespace Divisor
open AnalyticGeometry AnalyticGeometry.Cartier.Pullback KT3.IdealSequence
open CLPT

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {M : Serre.Coefficients AX} {U V T : Opens X}

abbrev image (i : A.object ⟶ AX.object) (M : Serre.Coefficients AX) :=
  ImageComparison.direct i (FlatIdeal.pull i M)

/-- Restriction as the unit of pullback/direct image adjunction. -/
def restrict (i : A.object ⟶ AX.object) (M : Serre.Coefficients AX) : M ⟶ image i M :=
  (Modules.proposition_3_99_ii (ringed i)).unit.app M

theorem pull_val (e : Frame M U) (h : T ≤ U) (s : sec M T) :
    val (FlatIdeal.along i e) (FlatIdeal.mono i h) ((restrict i M).val.app (op T) s) =
      i.val.c.app (op T) (val e h s) :=
  FramePullback.triv_coord (ringed i) (LinePull.one e) h s 0

theorem kernel_on (e : Frame M U) (h : T ≤ U) (s : sec M T) :
    (restrict i M).val.app (op T) s = 0 ↔ val e h s ∈ (defining i).onOpen T := by
  rw [KT3.IdealSequence.mem]
  have he := pull_val (i := i) e h s
  let c := val (FlatIdeal.along i e) (FlatIdeal.mono i h)
  constructor
  · intro hz
    rw [hz,map_zero] at he
    exact he.symm
  intro hz
  apply (Framing.coord (FlatIdeal.along i e) (FlatIdeal.mono i h)).injective
  exact he.trans (hz.trans (map_zero c).symm)

theorem kernel_iff (hI : Modules.Invertible (sheaf i)) (e : Frame M U)
    (b : Frame (sheaf i) U) (h : T ≤ U) (s : sec M T) :
    (restrict i M).val.app (op T) s = 0 ↔
      ∃ t, (base hI.finite M).val.app (op T) t = s := by
  rw [kernel_on e h]
  constructor
  · intro hm
    let z : sec (sheaf i) T := ⟨val e h s,hm⟩
    refine ⟨vec (kFrame hI.finite e b) h (val b h z),?_⟩
    apply (Framing.coord e h).injective
    change val e h _ = val e h _
    rw [base_val,val_vec,mul_comm]
    exact (eqn_multiple b h z).symm
  rintro ⟨t,rfl⟩
  rw [base_val,mul_comm]
  exact Ideal.mul_mem_left _ _ ((eqn_res b h).symm ▸ (vec b h 1).property)

theorem epi (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) :
    Epi (restrict i M) := by
  apply epi_of_local (R := AX.object)
  intro U s x hx
  obtain ⟨G,hg,⟨e⟩⟩ := slice_frame hM x
  let D := U ⊓ G
  let f := FlatIdeal.along i e
  let p : D ≤ U := inf_le_left
  let q : D ≤ G := inf_le_right
  let a := val f (FlatIdeal.mono i q) (resM (FlatIdeal.mono i p) s)
  obtain ⟨W,k,hw,t,ht⟩ := hi.lifts D a x ⟨hx,hg⟩
  refine ⟨W,k.trans p,hw,vec e (k.trans q) t,?_⟩
  apply (Framing.coord f (FlatIdeal.mono i (k.trans q))).injective
  refine (pull_val e (k.trans q) _).trans ?_
  rw [val_vec]
  refine ht.trans ?_
  have he := val_res f (FlatIdeal.mono i q) (FlatIdeal.mono i k)
    (resM (FlatIdeal.mono i p) s)
  rw [Descent.res_comp] at he
  exact he.symm

end Divisor
end
end KT3.CI.DP

#print axioms KT3.CI.DP.Divisor.pull_val
#print axioms KT3.CI.DP.Divisor.kernel_on
#print axioms KT3.CI.DP.Divisor.kernel_iff
#print axioms KT3.CI.DP.Divisor.epi
