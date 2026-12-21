import OpenWindows
import TransverseGerm

/-! # A single compact window works near each point of the zero section

Choose the transverse discs and a small convex comparison ball at the
normalization point. The compact neighborhood obtained there still contains
a neighborhood of every point of its interior. Neither these choices nor
the resulting open neighborhood depend on the radius or frame alignment. -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes

open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable [T2Space Y]
    {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (m : ℕ) (gy : Fundamental.Metric by') (v : Space gy) (w : HolOne bx)

namespace StepTwo

variable [MeasurableSpace Y] [BorelSpace Y]
    {hi gx gy} {C : NormalCover hi gx by'} (P : Panels C gy)
    {V : Submodule ℂ (Space gy)} {η : ℕ → Space gy} (L : OrthogonalLimit V η)
    (lift : V →ₗ[ℂ] HolOne bx) (k : ℕ)

variable {s b k} {T : ∀ n, Turns s (n+k)} (Z : Alignment s b k T)

variable {P L lift Z}

namespace RawSequence
open AxisSequence


theorem window_at_axis (j : chartIndex bx) (R : ResidueStalks.Patch i bx by')
    (W : AdaptedLaurent F (H (q+1+1)))
    (hs : i.val.base W.origin ∈ (PoleChart.chosen bx j).source)
    (hu : axis i j W ∈ W.U) (ha : W.k ∈ W.active)
    (ho : ∀ l ∈ W.active, W.origin ∈ O l)
    (ht : ∀ l ∈ W.active, Nonempty (W.Coordinates l (axis i j W)))
    (hz : ∀ l ∈ W.active, W.w l (W.z (axis i j W)) = 0) :
    ∀ᶠ x in 𝓝 (i.val.base W.origin), ∀ {t : ℝ} {ht : 0 < t} {hr : t < P.radius}
      (D : RawSequence (b := b) P ht hr L lift T) (Z : Alignment s b k T),
      (D.normalize Z).stable j R W → Nonempty ((D.normalize Z).Window x) := by
  let c := PoleChart.chosen bx j
  let p := axis i j W
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp W.ho p hu
  obtain ⟨S,hS,hdisc⟩ := W.disc_neighborhood (x := p)
    (fun l hl => (Classical.choice (ht l hl)).on_axis (hz l hl))
  obtain ⟨K,hK,hc,hsub,M,hKM,hc',hv,hM,hp⟩ := compact_comparison
    Metric.isOpen_ball (convex_ball p r) (Metric.mem_ball_self hr) (Metric.mem_ball_self hr) hS
  have hm : M ⊆ W.U := hM.trans hr'
  have hi : interior K ∈ 𝓝 (c (i.val.base W.origin)) :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hK)
  filter_upwards [c.open_source.mem_nhds hs,(c.continuousAt hs).preimage_mem_nhds hi] with x hx hx'
  intro t ht' hr'' D Z h
  exact ⟨⟨j,R,W,hx,ha,ho,K,mem_interior_iff_mem_nhds.mp hx',hc,hKM.trans hm,hdisc K hsub hc,
    M,hKM,hc',hv,hm,hp,h⟩⟩

end RawSequence
end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.RawSequence.window_at_axis
