import CIOverlapParam
import CIOverlapZero
import CoordinateChoice
import JetDivisionIdeal

/-! # The geometric defining ideal is the coordinate ideal under the stalk isomorphism -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {e : Y → X} {U V : Opens Y} {n m r : ℕ} {p : Y}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open QuotientCoherence (germAt)
open KT3.Jet KT3.IdealSequence AnalyticGeometry
open KT3.SerreRestriction.StepTwo.ProductCover

namespace Patch
variable {i : A.object ⟶ AX.object}
    (P : Patch A AX (show Y → X from i.val.base) U n r)
    (hi : ClosedEmbedding.Presentation i)
    (hp : p ∈ U)


include hi in
theorem vanishes {W : Opens X} (hw : i.val.base p ∈ W) (s : AX.Ring W) :
    germAt AX.object hw s ∈ (defining i).atPoint (i.val.base p) ↔
      ∀ᶠ y in 𝓝 p, Atlas.extend s (i.val.base y) = 0 := by
  rw [defining,vanishing_germ]
  have ht := i.val.base.hom.continuous.continuousAt (x := p) |>.tendsto
  constructor
  · intro h
    filter_upwards [ht.eventually h,ht.eventually (W.isOpen.eventually_mem hw)] with y hy hy'
    exact (Atlas.extend_eq s ⟨_,hy'⟩).trans ((Atlas.value s ⟨_,hy'⟩).symm.trans (hy hy' ⟨y,rfl⟩))
  intro h
  have hind : Topology.IsInducing (show Y → X from i.val.base) := hi.closed.isInducing
  filter_upwards [CoordinateChoice.on_branch hind h] with x hx hx' hy
  obtain ⟨y,rfl⟩ := hy
  exact (Atlas.value s ⟨_,hx'⟩).trans ((Atlas.extend_eq s ⟨_,hx'⟩).symm.trans (hx y rfl))

include hp in
theorem zero_axis (f : X → ℂ) :
    (∀ᶠ y in 𝓝 p, f (i.val.base y) = 0) ↔
      ∀ᶠ z in 𝓝 ((A.chart p).e p), (f ∘ (P.param hp).into) (z,0) = 0 := by
  let c := (A.chart p).e
  constructor
  · intro h
    filter_upwards [(c.tendsto_symm (A.mem p)).eventually h,P.param_zero hp] with z hz he
    rw [Function.comp_apply,he]
    exact hz
  intro h
  have ht := (c.continuousAt (A.mem p)).tendsto
  filter_upwards [ht.eventually h,ht.eventually (P.param_zero hp),
    c.eventually_left_inverse (A.mem p)] with y hy he he'
  change (P.param hp).into (c y,0) = i.val.base (c.symm (c y)) at he
  rw [he'] at he
  exact (congrArg f he.symm).trans hy

include hi hp in
theorem map_defining :
    Ideal.map (P.param hp).equiv.toRingHom ((defining i).atPoint (i.val.base p)) =
      normalIdeal ((A.chart p).e p) (Fin r) := by
  apply Ideal.ext
  intro a
  obtain ⟨b,rfl⟩ := (P.param hp).equiv.surjective a
  obtain ⟨W,hw,s,rfl⟩ := represent AX (i.val.base p) b
  have h : ∀ b : LocalRing AX.object (i.val.base p),
      (P.param hp).equiv b ∈ Ideal.map (P.param hp).equiv.toRingHom
        ((defining i).atPoint (i.val.base p)) ↔ b ∈ (defining i).atPoint (i.val.base p) := by
    intro b
    rw [Ideal.mem_map_iff_of_surjective (P.param hp).equiv.toRingHom (P.param hp).equiv.surjective]
    exact ⟨fun ⟨u,hu,e⟩ => (P.param hp).equiv.injective e ▸ hu,fun hb => ⟨b,hb,rfl⟩⟩
  rw [h,vanishes hi hw s,P.zero_axis hp,(P.param hp).equiv_germ,normal_zero_iff]

include hi hp in
theorem mem_power (d : ℕ) (b : LocalRing AX.object (i.val.base p)) :
    b ∈ (defining i).atPoint (i.val.base p) ^ d ↔
      (P.param hp).equiv b ∈ normalIdeal ((A.chart p).e p) (Fin r) ^ d := by
  rw [← P.map_defining hi hp,← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective (P.param hp).equiv.toRingHom (P.param hp).equiv.surjective]
  exact ⟨fun h => ⟨b,h,rfl⟩,fun ⟨u,hu,e⟩ => (P.param hp).equiv.injective e ▸ hu⟩

end Patch
end
end KT3.CI
#print axioms KT3.CI.Patch.vanishes
#print axioms KT3.CI.Patch.zero_axis
#print axioms KT3.CI.Patch.map_defining
#print axioms KT3.CI.Patch.mem_power
