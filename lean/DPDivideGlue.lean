import LinearRescale
import VolumeFrame

/-! # Global sections from holomorphic components in overlapping line frames -/

open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8400
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
open HolBundle AnalyticGeometry
open KT3.ResidueStalks.VolumeFrame (shrink)
variable {X : TopCat.{0}} {A : Atlas X} {n m : ℕ}
namespace Divide

variable {M : Modules.Mod A.object.space.toRingedSpace} {U V T : Opens X}

theorem agree (a : Frame M U) (b : Frame M V) (h : T ≤ U) (k : T ≤ V)
    (f : A.Ring U) (g : A.Ring V)
    (he : ∀ z : T, f.val ⟨z,h z.property⟩ = ratio a b z * g.val ⟨z,k z.property⟩) :
    resM h (vec a le_rfl f) = resM k (vec b le_rfl g) := by
  apply (Framing.coord a h).injective
  change val a h _ = val a h _
  rw [← vec_res,← vec_res,val_vec,Framing.val_change a b h k,val_vec]
  apply Subtype.ext
  funext z
  have eq := he z
  rw [ratio_on a b h k z,Atlas.value (A := A) (W := T)] at eq
  exact eq

theorem glue {ι : Type} (W : ι → Opens X) (cov : ∀ x, ∃ i, x ∈ W i)
    (b : ∀ i, Frame M (W i)) (f : ι → X → H m)
    (hg : ∀ i x, x ∈ W i → A.Good (f i) x)
    (he : ∀ i j x, x ∈ W i → x ∈ W j → f i x = ratio (b i) (b j) x • f j x) :
    ∃ t : Fin m → Frame.sec M ⊤, ∀ i x, x ∈ W i → components t (b i) x = f i x := by
  let R := A.object.space.toRingedSpace
  let a (l : Fin m) (i : ι) : A.Ring (W i) :=
    A.ofGood (W i) (fun z => f i z l) (fun x hx => Atlas.good_pi.mp (hg i x hx) l)
  let u (l : Fin m) (i : ι) := vec (b i) le_rfl (a l i)
  have hc : (⊤ : Opens X) ≤ iSup W := fun x _ => Opens.mem_iSup.mpr (cov x)
  have h (l : Fin m) : ∃ t : Frame.sec M ⊤, ∀ i, resM le_top t = u l i := by
    refine (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{0}
      (Modules.ring R)).obj M) W ⊤ (fun _ => homOfLE le_top) hc (u l) ?_).exists
    intro i j
    exact agree (b i) (b j) inf_le_left inf_le_right (a l i) (a l j)
      (fun z => congrFun (he i j z z.property.1 z.property.2) l)
  choose t ht using h
  refine ⟨t,fun i x hx => ?_⟩
  funext l
  let z : W i := ⟨x,hx⟩
  refine (components_val t (b i) le_rfl z l).trans ?_
  rw [ht l i]
  unfold u
  rw [val_vec,Atlas.value (A:=A) (W:=W i)]
  rfl

theorem glue_sub {ι : Type} (W V : ι → Opens X) (cov : ∀ x, ∃ i, x ∈ W i)
    (sub : ∀ i, W i ≤ V i) (b : ∀ i, Frame M (V i)) (f : ι → X → H m)
    (hg : ∀ i x, x ∈ W i → A.Good (f i) x)
    (he : ∀ i j x, x ∈ W i → x ∈ W j → f i x = ratio (b i) (b j) x • f j x) :
    ∃ t : Fin m → Frame.sec M ⊤, ∀ i x, x ∈ W i → components t (b i) x = f i x := by
  let d (i : ι) := shrink (b i) (sub i)
  have ht (i j : ι) (x : X) (hi : x ∈ W i) (hj : x ∈ W j) :
      ratio (d i) (d j) x = ratio (b i) (b j) x := by
    let z : ↥(W i ⊓ W j) := ⟨x,hi,hj⟩
    exact (ratio_on _ _ inf_le_left inf_le_right z).trans
      (ratio_on (b i) (b j) (inf_le_left.trans (sub i)) (inf_le_right.trans (sub j)) z).symm
  obtain ⟨t,h⟩ := glue W cov d f hg (fun i j x hi hj => by
    rw [ht i j x hi hj]
    exact he i j x hi hj)
  refine ⟨t,fun i x hx => ?_⟩
  refine Eq.trans ?_ (h i x hx)
  funext l
  let z : W i := ⟨x,hx⟩
  exact (components_val t (b i) (sub i) z l).trans
    (components_val t (d i) le_rfl z l).symm

end Divide
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Divide.agree
#print axioms KT3.CI.DP.Blow.Divide.glue
#print axioms KT3.CI.DP.Blow.Divide.glue_sub
