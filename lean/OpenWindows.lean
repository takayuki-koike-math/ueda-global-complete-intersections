import RawLimits
import DiscWindows
import CompactCone

/-! # Compact estimates on open adapted coordinate neighborhoods -/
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
    {t : ℝ} (ht : 0 < t) (hr : t < P.radius)
    {V : Submodule ℂ (Space gy)} {η : ℕ → Space gy} (L : OrthogonalLimit V η)
    (lift : V →ₗ[ℂ] HolOne bx) (k : ℕ)

variable {s b k} {T : ∀ n, Turns s (n+k)} (Z : Alignment s b k T)

variable {P ht hr L lift Z}

namespace RawSequence
open AxisSequence

variable (D : RawSequence (b := b) P ht hr L lift T)

/-- A fixed open chart is present on a tail. The index in the atlas may
vary. No choice of compact comparison set or disc family is required. -/
structure Neighborhood (x : X) where
  j : chartIndex bx
  R : ResidueStalks.Patch i bx by'
  W : AdaptedLaurent F (H (q+1+1))
  source : x ∈ (PoleChart.chosen bx j).source
  mem : PoleChart.chosen bx j x ∈ W.U
  active : W.k ∈ W.active
  shared : ∀ l ∈ W.active, W.origin ∈ O l
  productChart : ∀ l ∈ W.active, Nonempty (W.Transverse l (PoleChart.chosen bx j x))
  convex : Convex ℝ W.U
  origin : axis i j W ∈ W.U
  fixed : ∀ᶠ n in atTop, ∃ hn : n ∈ D.S, ∃ r : (D.data n hn).I,
    let l := (D.data n hn).patch r
    l.j = j ∧ l.R = R ∧ l.D = W

def OpenCover : Prop :=
  ∀ x ∈ (P.innerTube ht hr).Ω, Nonempty (D.Neighborhood x)

variable {D}

theorem covered (h : D.OpenCover) (Z : Alignment s b k T) : (D.normalize Z).Covered := by
  intro x hx
  obtain ⟨B⟩ := h x hx
  obtain ⟨S,hS,hs⟩ := B.W.disc_neighborhood B.productChart
  obtain ⟨K,hK,hc,hsub,M,hi',hc',hv,hM,hp⟩ :=
    compact_comparison B.W.ho B.convex B.mem B.origin hS
  exact ⟨⟨B.j,B.R,B.W,B.source,B.active,B.shared,K,hK,hc,hi'.trans hM,hs K hsub hc,
    M,hi',hc',hv,hM,hp,B.fixed⟩⟩

end RawSequence

def OpenSupply (b : J → ℕ → ℂ) (P : Panels C gy) (L : OrthogonalLimit V η)
    (lift : V →ₗ[ℂ] HolOne bx) (T : ∀ n, Turns s (n+k)) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, ∀ hr : t < P.radius,
    ∃ D : RawSequence (b := b) P ht hr L lift T, D.OpenCover

theorem OpenSupply.supply (h : OpenSupply b P L lift T) : Supply b P L lift T := by
  filter_upwards [h] with t hh
  intro ht hr
  obtain ⟨D,hD⟩ := hh ht hr
  exact ⟨D,RawSequence.covered hD⟩

end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.RawSequence.covered
#print axioms KT3.SerreRestriction.StepTwo.OpenSupply.supply
