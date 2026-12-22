import DPKPEllipticMass
import JetDivisionGerm

/-! # §2.1. Local generator of the point ideal on a smooth curve -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

variable {T : Stage} [T2Space T.X] [SecondCountableTopology T.X]
    [CompactSpace T.X] [ConnectedSpace T.X] (b : T.A.Pure 1)

open QuotientCoherence (germAt)

variable {W : Opens T.X} {x p : T.X}

omit [SecondCountableTopology T.X] [CompactSpace T.X] [ConnectedSpace T.X] in
theorem elliptic_zero_iff (hx : x ∈ W) (w : T.A.Ring W)
    (he : Ideal.span {germAt T.A.object hx w} = T.A.idealStalk {p} x) :
    Atlas.extend w x = 0 ↔ x = p := by
  rw [Atlas.extend_eq w (⟨x,hx⟩ : W),← Atlas.value]
  change T.A.object.germValue x (germAt T.A.object hx w) = 0 ↔ _
  rw [T.A.object.germValue_eq_zero]
  constructor
  · intro hn
    by_contra h
    rw [T.A.pointIdeal_stalk_off h] at he
    exact hn (Ideal.span_singleton_eq_top.mp he)
  intro h
  subst p
  rw [T.A.pointIdeal_stalk] at he
  change germAt T.A.object hx w ∈ IsLocalRing.maximalIdeal (LocalRing T.A.object x)
  rw [← he]
  exact Ideal.subset_span (Set.mem_singleton _)

omit [SecondCountableTopology T.X] [CompactSpace T.X] [ConnectedSpace T.X] [T2Space T.X] in
theorem elliptic_parameter (hx : x ∈ W) (w : T.A.Ring W)
    (he : Ideal.span {germAt T.A.object hx w} = T.A.idealStalk {x} x) :
    ∃ u : T.X → ℂ, T.A.Good u x ∧ ∀ᶠ y in 𝓝 x,
      b.coord x y 0 - b.coord x x 0 = Atlas.extend w y * u y := by
  let c := b.coord x
  let D : Opens T.X := ⟨c.source,c.open_source⟩
  let v := fun y => c y 0 - c x 0
  have hd : x ∈ D := b.mem x
  have hv : ∀ y ∈ D, T.A.Good v y :=
    fun _ hy => (Atlas.good_pi.mp (Atlas.good_chart (b.admitted x) hy) 0).sub (Atlas.good_const _)
  let t := Atlas.ofGood T.A D v hv
  have hm : germAt T.A.object hd t ∈ T.A.idealStalk {x} x := by
    rw [T.A.pointIdeal_stalk]
    apply (T.A.object.germValue_eq_zero x _).mp
    change T.A.object.value (U := D) ⟨x,hd⟩ t = 0
    rw [Atlas.value]
    exact sub_self _
  rw [← he,Ideal.mem_span_singleton] at hm
  obtain ⟨z,hz⟩ := hm
  obtain ⟨V,hy,u,rfl⟩ := T.A.object.space.presheaf.exists_germ_eq z
  have h := (KT3.Jet.germ_product hd hy hx t u w 1).mp (by rw [pow_one];exact hz)
  refine ⟨Atlas.extend (A := T.A) u,Atlas.extend_good u hy,?_⟩
  filter_upwards [h,D.isOpen.eventually_mem hd] with y h' hy'
  rw [pow_one] at h'
  exact (Atlas.extend_eq t ⟨y,hy'⟩).symm.trans h'

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.elliptic_zero_iff
#print axioms KT3.CI.DP.Down.Bertini.elliptic_parameter
