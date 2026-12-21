import LinearRescale
import CISelection

/-! # Extension of the unitary transition law across the first hypersurface -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

/-- In product coordinates the complement of the first equation is dense
at every point of the coordinate domain, also away from the common zero set. -/
theorem Product.first_dense {w : X → H (r+1)} (B : Product i n (r+1) p T w)
    (hx : x ∈ B.c.source) : x ∈ closure {z | w z 0 ≠ 0} := by
  by_cases h : w x 0 = 0
  · let c := splitChart n (r+1) B.c
    let z : ℂ → H n × H (r+1) := fun t => ((c x).1,fun a => (c x).2 a + t)
    have hx' : x ∈ c.source := hx
    have h0 : (c x).2 0 = 0 := (congrFun (B.last x hx) 0).trans h
    have hz : Tendsto z (𝓝[≠] 0) (𝓝 (c x)) := by
      have hc : Continuous z := by unfold z; fun_prop
      have he : z 0 = c x := by simp [z]
      exact he ▸ hc.continuousAt.continuousWithinAt (x := 0) (s := {0}ᶜ)
    apply mem_closure_of_tendsto ((c.tendsto_symm hx').comp hz)
    filter_upwards [self_mem_nhdsWithin,hz.eventually
      (c.open_target.eventually_mem (c.map_source hx'))] with t ht htz
    change w (c.symm (z t)) 0 ≠ 0
    rw [← B.last _ (c.map_target htz)]
    change (c (c.symm (z t))).2 0 ≠ 0
    rw [c.right_inv htz]
    change (c x).2 0 + t ≠ 0
    rwa [h0,zero_add]
  exact subset_closure (show x ∈ {z | w z 0 ≠ 0} from h)

theorem first_ratio {s : Fin (r+1) → Frame.sec M ⊤}
    (a : Frame M V) (b : Frame M W) (ha : x ∈ V) (hb : x ∈ W)
    (hd : x ∈ closure {z | components s b z 0 ≠ 0})
    (h : ∀ z ∈ V ⊓ W, ‖components s a z 0‖ = ‖components s b z 0‖) :
    ‖ratio a b x‖ = 1 := by
  have hx : x ∈ V ⊓ W := ⟨ha,hb⟩
  have hg : AX.Good (ratio a b) x := Atlas.extend_good (A := AX) (W := V ⊓ W) _ hx
  let S := {z | components s b z 0 ≠ 0}
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hd
  refine tendsto_nhds_unique_of_eventuallyEq
    (hg.continuousAt.norm.tendsto.mono_left (show 𝓝[S] x ≤ 𝓝 x from nhdsWithin_le_nhds))
    tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((V ⊓ W).isOpen.mem_nhds hx)]
    with z hz hzt
  have e : components s a z 0 = ratio a b z * components s b z 0 :=
    congrFun (components_change s a b hzt.1 hzt.2) 0
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (show components s b z 0 ≠ 0 from hz))
  change ‖ratio a b z‖ * _ = 1 * _
  rw [one_mul,← norm_mul,← e,h z hzt]

end
end KT3.CI
#print axioms KT3.CI.Product.first_dense
#print axioms KT3.CI.first_ratio
