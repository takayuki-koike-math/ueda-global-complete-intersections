import DPStrictIso
import DPStrictTransverse
import SliceZero

/-! # §2.1. The strict transforms of a transverse system of global sections

Apply the chart calculation to the original holomorphic sections, with
the same notion of transversality and no other zeros as in the main theorem.
The intersection statement is independent of how the point blow-up was
presented. -/
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed Descent

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {r : ℕ} {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin r → Descent.Frame.sec M ⊤} {W : Opens X} {x : X}

def zeroSet (s : Fin r → Descent.Frame.sec M ⊤) (j : Fin r) : Set X :=
  {x | ∀ (U : Opens X) (a : Descent.Frame M U), x ∈ U → components s a x j = 0}

theorem zero_iff (s : Fin r → Descent.Frame.sec M ⊤)
    (a : Descent.Frame M W) (hx : x ∈ W) (j : Fin r) :
    x ∈ zeroSet s j ↔ components s a x j = 0 := by
  refine ⟨fun h => h W a hx,?_⟩
  intro h V b hv
  rw [components_change s b a hv hx,Pi.smul_apply,h,smul_zero]

theorem zero_closed (s : Fin r → Descent.Frame.sec M ⊤) (j : Fin r) :
    IsClosed (zeroSet s j) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  change ¬ ∀ (U : Opens X) (a : Descent.Frame M U), y ∈ U → components s a y j = 0 at hy
  push Not at hy
  obtain ⟨U,a,hu,hn⟩ := hy
  have hc := (Atlas.good_pi.mp (components_good s a hu) j).continuousAt
  filter_upwards [U.isOpen.eventually_mem hu,hc.eventually (isOpen_ne.mem_nhds hn)] with z hz h
  exact fun he => h ((zero_iff s a hz j).mp he)

theorem zero_image (bx : AX.Pure (1+r)) (hM : Modules.Invertible M)
    (tr : IsTransverse i bx s) (hz : NoOtherZeros i s) :
    (⋂ j, zeroSet s j) = Set.range (show Y → X from i.val.base) := by
  ext y
  rw [mem_iInter]
  obtain ⟨U,hu,⟨a⟩⟩ := slice_frame hM y
  constructor
  · intro h
    exact hz _ _ a hu (funext fun j => (zero_iff s a hu j).mp (h j))
  rintro ⟨p,rfl⟩ j
  exact (zero_iff s a hu j).mpr (congrFun (tr.at_frame p a hu).1 j)

theorem section_center (bx : AX.Pure (1+r)) (tr : IsTransverse i bx s) (q : Y) :
    ∃ (U : Opens X) (a : Descent.Frame M U)
      (c : Center AX (i.val.base q) r) (e : ProjectiveAtlas.Frame (H (r+1)) r),
      c.e.source ⊆ (U : Set X) ∧ Adapted c e (components s a) := by
  obtain ⟨U,a,hu,hz,hd⟩ := tr q
  obtain ⟨c,e,h⟩ := adapted_center bx (U.isOpen.mem_nhds hu) (components_good s a hu) hz hd
  exact ⟨U,a,c,e,h⟩

variable [T1Space X]

theorem section_intersection (bx : AX.Pure (1+r)) (hM : Modules.Invertible M)
    (tr : IsTransverse i bx s) (hz : NoOtherZeros i s) (q : Y)
    (d : Center AX (i.val.base q) r) :
    (⋂ j, transform d (zeroSet s j)) =
      transform d (Set.range (show Y → X from i.val.base)) := by
  obtain ⟨U,a,c,e,hsub,hw⟩ := section_center bx tr q
  rw [← zero_image bx hM tr hz]
  exact any_intersection c e d hw (zero_closed s) (fun _ hx => zero_iff s a (hsub hx))

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.zero_iff
#print axioms KT3.CI.DP.Strict.zero_closed
#print axioms KT3.CI.DP.Strict.zero_image
#print axioms KT3.CI.DP.Strict.section_center
#print axioms KT3.CI.DP.Strict.section_intersection
