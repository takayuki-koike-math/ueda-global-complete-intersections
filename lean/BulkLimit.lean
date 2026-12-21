import CompactCarrierIntegral
import CompactEvaluation
import BulkMeasure
import CompactWedge

/-! # Convergence of the actual embedded-domain current in degree n+1

Use a single compact partition of the ambient manifold. For each of its
terms only the pullback over a compact subset of the half-space matters.
There is no condition on the sequence of forms off the closed domain.
-/
namespace KT3
open Filter Topology MeasureTheory TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open BoxFormStokes
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace SerreTube.Bulk
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    (P : EmbeddedBoundary.Patch E Ω n)
    (f : ℕ → SmoothForms (m := n+1) C) (g : SmoothForms (m := n+1) C)
    (h : OnCompact C Ω (fun i => scalarForm C (f i)) (scalarForm C g))

include h in
theorem integral_limit (hΩ : IsClosed Ω)
    (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯) (hw : IsCompact (tsupport w))
    (hs : tsupport w ⊆ P.ambient) :
    Tendsto (fun i => P.integral C (weight C w (f i))) atTop
      (𝓝 (P.integral C (weight C w g))) := by
  let L : Compacts X := ⟨tsupport w,hw⟩
  let D := (P.carrier hΩ L hs : Set (Model n))
  have hD : IsCompact D := (P.carrier hΩ L hs).isCompact
  have hd : D ⊆ P.slice := P.param_subset hs
  have hU : D ⊆ P.domain := hd.trans inter_subset_left
  have hi (v : SmoothForms (m := n+1) C) :
      IntegrableOn (P.value (scalarForm C (weight C w v))) P.slice :=
    integrable C P _ hΩ L hs (weight_supported C w v)
  have hz (v : SmoothForms (m := n+1) C) (z : Model n) (hs' : z ∈ P.slice) (hn : z ∉ D) :
      P.value (scalarForm C (weight C w v)) z = 0 :=
    P.value_vanishes C _ (weight_supported C w v) (fun he => hn (P.mem_carrier hs' he))

  have hh := h.pullback P.param P.open_domain P.smooth hD hU (fun _ hy => (P.maps (hd hy)).1)
  have hw' : ContinuousOn (w ∘ P.param) D :=
    w.contMDiff.continuous.comp_continuousOn (P.smooth.continuousOn.mono hU)
  let L' := P.sign • ContinuousAlternatingMap.apply ℝ (Model n) ℂ (frame n)
  have hp := CompactCarrier.weighted hD hh hw' L'
  unfold Patch.integral
  refine CompactCarrier.integral P.measurable_slice hD hd (fun i => hi (f i)) (hi g)
    (fun i z hzs hn => (hz (f i) z hzs hn).trans (hz g z hzs hn).symm) ?_
  intro u hu
  filter_upwards [hp u hu] with i h' z hz'
  rw [weighted,weighted]
  exact h' z hz'

variable [T2Space X] [CompactSpace X] {ι : Type} (B : EmbeddedBoundary.Atlas E Ω n ι)
    (K : CompactExhaustion X)

theorem current_limit {a : ℕ → TubeTest C K (n+1)} {c : TubeTest C K (n+1)}
    (ha : OnCompact C Ω (fun i => scalarForm C (a i).val) (scalarForm C c.val)) :
    Tendsto (fun i => B.current C K (a i)) atTop (𝓝 (B.current C K c)) := by
  let T : B.Splitting univ := B.partition ⟨univ,isCompact_univ⟩
  have he (z : TubeTest C K (n+1)) :
      B.current C K z = ∑ i : T.Index,
        (B.patch (T.chart i)).integral C (weight C (T.weight i) z.val) := by
    have hs : z.val ∈ (C.formCover (Fin (n+1))).supported univ :=
      fun x hx => (hx (mem_univ x)).elim
    rw [B.current_apply C K z ⟨univ,isCompact_univ⟩ T hs,B.total_apply]
  simp only [he]
  exact tendsto_finsetSum _ (fun i _ => integral_limit C (B.patch (T.chart i))
    (fun k => (a k).val) c.val ha B.closed (T.weight i) (T.compact i) (T.subordinate i))

end SerreTube.Bulk

namespace FixedTube
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b : ℕ → H} (S : FixedTube H b) [CompactSpace S.F.M]

theorem bulk_limit (h : OnCompact S.F.C S.F.Ω (fun i => scalarForm S.F.C (S.s i).val) 0)
    (v : H) : Tendsto (fun i => S.bulk i v) atTop (𝓝 0) := by
  let z : TubeTest S.F.C S.F.K (S.F.n+1) := 0
  have hz : scalarForm S.F.C z.val = 0 :=
    (scalarFormLM S.F.C (p := S.F.n+1)).map_zero
  rw [← hz] at h
  have hw := h.wedgeOne (S.α v) (S.smooth v)
  have h0 : S.F.D.current S.F.C S.F.K
      (wedgeOne S.F.C S.F.K (S.α v) (S.smooth v) z) = 0 := by
    have cast_zero {k l : ℕ} (e : k = l) :
        (congrArg (TubeTest S.F.C S.F.K) e).mp (0 : TubeTest S.F.C S.F.K k) = 0 := by
      subst l
      rfl
    unfold wedgeOne z
    rw [map_zero,cast_zero (Nat.add_comm 1 (S.F.n+1)),map_zero]
  have he := SerreTube.Bulk.current_limit S.F.C S.F.D S.F.K hw
  rw [h0] at he
  exact he

end FixedTube
end
end KT3
#print axioms KT3.SerreTube.Bulk.integral_limit
#print axioms KT3.SerreTube.Bulk.current_limit
#print axioms KT3.FixedTube.bulk_limit
