import V6NormalDifferential
import V6NormalSum
import ResiduePatch
import Mathlib.Algebra.Exact.Basic

/-! # The exact tangent sequence for the common zeros of the given sections -/
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.ComplexTangent
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Normal
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {N n r : ℕ}
    {M : Modules.Mod AX.object.space.toRingedSpace} {s : Fin r → Frame.sec M ⊤}
    {bx : AX.Pure N} {L : HolBundle.Object AX 1}

open AnalyticGeometry.Adjunction Atlas
open CLPT.BundleFrame

abbrev restricted (i : A.object ⟶ AX.object) (L : HolBundle.Object AX 1) :=
  L.data.pullObject (Atlas.regular_of_morphism i)

abbrev ambient (i : A.object ⟶ AX.object) (bx : AX.Pure N) :=
  (TA bx).data.pullObject (Atlas.regular_of_morphism i)

variable (e : M ≅ L.sheaf)
local notation "D" => differential e i bx s
local notation "G" => copies (restricted i L) r

theorem differential_holomorphic (tr : Transverse i bx s) :
    (ambient i bx).data.IsMap (G).data D := by
  let f := Atlas.regular_of_morphism i
  apply ((ambient i bx).data.map_iff (G).data).mpr
  apply BundleSections.compatible_of_good
  intro v y hv
  apply (copies_good _ _).mpr
  intro k
  let x : X := i.val.base y
  obtain ⟨j,hj⟩ := L.data.cover x
  apply (pull_good L f (i := j) (y := y) hj _).mpr
  apply good_pi.mpr
  intro l
  rw [Subsingleton.elim l 0]
  have h₁ := (pull_good (TA bx) f (i := x) (y := y) (bx.mem x) v).mp hv
  have h₂ := grad_good bx (entry_good (s := s) e hj k) (bx.mem x)
  apply ((h₂.comp (f y)).clm_apply h₁).congr
  filter_upwards [(f y).1.eventually ((L.data.U j).isOpen.eventually_mem hj),
    (f y).1.eventually ((bx.coord x).open_source.eventually_mem (bx.mem x))] with z h h'
  exact (differential_read e tr z x h h' (v z) k).symm

theorem onto (tr : Transverse i bx s) (y : Y) : Surjective (D y) := by
  let x : X := i.val.base y
  obtain ⟨j,hj⟩ := L.data.cover x
  intro u
  obtain ⟨v,hv⟩ := (tr.at_frame y (frame e j) hj).2 (fun k => L.data.read j x (u k) 0)
  refine ⟨(TA bx).data.write x x v,?_⟩
  funext k
  apply (L.data.frameEquiv j x hj).injective
  change L.data.read j x (D y _ k) = L.data.read j x (u k)
  funext l
  rw [Subsingleton.elim l 0,differential_read e tr y x hj (bx.mem x),
    (TA bx).data.read_write (i := x) (bx.mem x),grad_entry e hj]
  exact congrFun hv k

variable (by' : A.Pure n)
local notation "T" => inclusionMap bx by' i.val.base

theorem vanishes (tr : Transverse i bx s) (y : Y) (v : (TA by').V y) :
    D y (T y v) = 0 := by
  let x : X := i.val.base y
  let f := Atlas.regular_of_morphism i
  obtain ⟨j,hj⟩ := L.data.cover x
  funext k
  have hz : entry e s j k ∘ i.val.base =ᶠ[𝓝 y] 0 := by
    filter_upwards [(f y).1.eventually ((L.data.U j).isOpen.eventually_mem hj)] with z h
    exact congrFun (tr.at_frame z (frame e j) h).1 k
  have hc := composition bx by' i.val.base f (by'.mem y) (bx.mem x) (entry_good (s := s) e hj k)
  rw [grad_zero by' hz (by'.mem y)] at hc
  apply (L.data.frameEquiv j x hj).injective
  change L.data.read j x (D y (T y v) k) = L.data.read j x 0
  funext l
  rw [Subsingleton.elim l 0,map_zero,differential_read e tr y x hj (bx.mem x),
    inclusion_coord bx by' i.val.base f (by'.mem y) (bx.mem x)]
  exact DFunLike.congr_fun hc.symm ((TA by').data.read y y v)

theorem kernel_eq (hi : ClosedEmbedding.Presentation i) (tr : Transverse i bx s)
    (hz : NoOtherZeros i s) (y : Y) : LinearMap.range (T y) = LinearMap.ker (D y) := by
  let _ := (TA bx).data.finiteDimensional (i.val.base y)
  let _ := (TA by').data.finiteDimensional y
  let _ := L.data.finiteDimensional (i.val.base y)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    exact vanishes e by' tr y v
  rw [LinearMap.finrank_range_of_inj (inclusion_injective bx by' i.val.base
    (ResidueStalks.immersion hi) y),(TA by').data.rank]
  have he := (D y).finrank_range_add_finrank_ker
  have hr : Module.finrank ℂ (Fin r → L.V (i.val.base y)) = r := (G).data.rank y
  rw [LinearMap.range_eq_top.mpr (onto e tr y),finrank_top,hr,(TA bx).data.rank] at he
  have hd := codimension hi tr hz y
  rw [by' y] at hd
  omega

theorem exact_fiber (hi : ClosedEmbedding.Presentation i) (tr : Transverse i bx s)
    (hz : NoOtherZeros i s) (y : Y) :
    Injective (T y) ∧ Function.Exact (T y) (D y) ∧ Surjective (D y) := by
  refine ⟨inclusion_injective bx by' i.val.base (ResidueStalks.immersion hi) y,?_,onto e tr y⟩
  intro v
  change v ∈ LinearMap.ker (D y) ↔ v ∈ LinearMap.range (T y)
  rw [kernel_eq e by' hi tr hz]

end
end KT3.CI.Normal
#print axioms KT3.CI.Normal.differential_holomorphic
#print axioms KT3.CI.Normal.onto
#print axioms KT3.CI.Normal.vanishes
#print axioms KT3.CI.Normal.kernel_eq
#print axioms KT3.CI.Normal.exact_fiber
