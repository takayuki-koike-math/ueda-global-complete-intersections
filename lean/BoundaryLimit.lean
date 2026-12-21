import FaceMeasure
import CompactWedge
import CompactCarrierIntegral
import CompactEvaluation
import CompactPullback

/-! # Boundary current limits using only coefficients on the boundary

Use the same ambient partition for every test. The actual face preimage
of the compact carrier is compact, even for an unbounded parameter chart. -/
namespace KT3.SerreTube
open Filter Topology MeasureTheory TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open BoxFormStokes
open scoped ContDiff Manifold ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Face
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    (P : EmbeddedBoundary.Patch E Ω n)


variable {Z : Set X} {f : ℕ → SmoothForms (m := n) C} {g : SmoothForms (m := n) C}
    (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)

theorem trace_tendsto (hΩ : IsClosed Ω) (hk : IsCompact (tsupport w))
    (hw : tsupport w ⊆ P.ambient) (hp : MapsTo (param P) (domain P) Z)
    (h : OnCompact C Z (fun i => scalarForm C (f i)) (scalarForm C g)) :
    Tendsto (fun i => P.trace C (weight C w (f i))) atTop (𝓝 (P.trace C (weight C w g))) := by
  let K : Compacts X := ⟨tsupport w,hk⟩
  let U := (P.carrier hΩ K hw : Set (Model n))
  let L := (Patch.face : Space n → Model n) ⁻¹' U
  have hs' : L ⊆ domain P := fun _ h => (P.param_subset hw h).1
  have hclosed : IsClosedEmbedding (Patch.face : Space n → Model n) := by
    let tail : Model n → Space n := fun y j => y j.succ
    have h : Function.LeftInverse tail Patch.face := fun _ => rfl
    exact h.isClosedEmbedding (continuous_pi fun j => continuous_apply j.succ)
      (faceMap_smooth n 0 0).continuous
  have hL : IsCompact L :=
    hclosed.isProperMap.isCompact_preimage (P.carrier hΩ K hw).isCompact
  have hi (a : SmoothForms (m := n) C) :
      IntegrableOn (value C P (weight C w a)) (domain P) :=
    integrable C P _ hΩ K hw (weight_supported C w a)
  simp only [trace]
  apply tendsto_const_nhds.smul
  apply Tendsto.neg
  refine CompactCarrier.integral (edge_open P).measurableSet hL hs' (fun i => hi (f i)) (hi g) ?_ ?_
  · intro i z hz hne
    have hn : param P z ∉ tsupport w := fun he => hne (P.mem_carrier (P.face_mem hz) he)
    have he : w (param P z) = 0 := by_contra fun hg => hn (subset_tsupport _ hg)
    rw [weighted,weighted,he,zero_smul,zero_smul]
  · have eq (a : SmoothForms (m := n) C) : value C P (weight C w a) =
        fun z => w (param P z) • value C P a z := funext (weighted C P w a)
    simp only [eq]
    exact CompactCarrier.weighted hL
      (h.pullback (param P) (edge_open P) (edge_smooth P) hL hs' (hp.mono_left hs'))
      (w.property.continuous.comp_continuousOn ((edge_smooth P).continuousOn.mono hs'))
      (ContinuousAlternatingMap.apply ℝ (Space n) ℂ (Pi.basisFun ℝ (Fin n)))

variable [T2Space X] [CompactSpace X] {ι : Type} (B : EmbeddedBoundary.Atlas E Ω n ι)
    (K : CompactExhaustion X)

theorem boundary_tendsto {a : ℕ → TubeTest C K n} {ξ : TubeTest C K n}
    (h : OnCompact C B.boundary (fun i => scalarForm C (a i).val) (scalarForm C ξ.val)) :
    Tendsto (fun i => B.boundaryCurrent C K (a i)) atTop (𝓝 (B.boundaryCurrent C K ξ)) := by
  let A := B.partition ⟨univ,isCompact_univ⟩
  have he (u : TubeTest C K n) : B.boundaryCurrent C K u =
      ∑ j : A.Index, (B.patch (A.chart j)).trace C (weight C (A.weight j) u.val) :=
    B.boundaryCurrent_apply C K u ⟨univ,isCompact_univ⟩ A (fun x hx => (hx (mem_univ x)).elim)
  simp only [he]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact trace_tendsto (Z := B.boundary) (f := fun i => (a i).val) (g := ξ.val) C (B.patch (A.chart j)) (A.weight j) B.closed
    (A.compact j) (A.subordinate j) (fun z hz => ⟨A.chart j,z,hz,rfl⟩) h

end Face
end
end KT3.SerreTube

namespace KT3.FixedTube
open Filter Topology ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {b : ℕ → H}
    (S : FixedTube H b) [CompactSpace S.F.M]

theorem boundary_limit
    (h : OnCompact S.F.C S.F.D.boundary (fun i => scalarForm S.F.C (S.a i).val)
      (scalarForm S.F.C S.ξ.val)) (v : H) :
    Tendsto (fun i => S.boundary i v) atTop (𝓝 (S.value v)) :=
  SerreTube.Face.boundary_tendsto S.F.C S.F.D S.F.K
    (h.wedgeOne (S.α v) (S.smooth v))

end KT3.FixedTube
#print axioms KT3.FixedTube.boundary_limit
#print axioms KT3.SerreTube.Face.trace_tendsto
#print axioms KT3.SerreTube.Face.boundary_tendsto
