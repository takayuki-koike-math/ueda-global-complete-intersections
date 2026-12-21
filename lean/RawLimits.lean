import AxisFormLimits
import OriginNormalization
import PoleCompactLimit

/-! # From phase-free chart inputs to the two Stokes current limits

For each radius the cover may vary, but it is chosen before the limiting
phase alignment. Only scalar point evaluations of the read map need be
continuous. -/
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
variable [SecondCountableTopology X] [T2Space Y]
    {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (m : ℕ) (gy : Fundamental.Metric by') (v : Space gy) (w : HolOne bx)
    (a : PoleForm hi bx by')

namespace StepTwo

variable [MeasurableSpace Y] [BorelSpace Y]
    {hi gx gy} {C : NormalCover hi gx by'} (P : Panels C gy)
    {t : ℝ} (ht : 0 < t) (hr : t < P.radius)
    {V : Submodule ℂ (Space gy)} {η : ℕ → Space gy} (L : OrthogonalLimit V η)
    (lift : V →ₗ[ℂ] HolOne bx) (k : ℕ)


variable {s b k} {T : ∀ n, Turns s (n+k)} (Z : Alignment s b k T)

variable {P ht hr L lift Z}


variable (P ht hr L lift T)

structure RawSequence where
  S : Set ℕ
  large : S ∈ (atTop : Filter ℕ)
  data : ∀ n ∈ S, RawAtlas hi gx s b (L.φ n + k) gy (L.b (L.φ n))
    (lift (L.parameter n)) (P.innerTube ht hr).Ω (T (L.φ n))

variable {P ht hr L lift T}

def RawSequence.normalize (D : RawSequence (b := b) P ht hr L lift T) (Z : Alignment s b k T) :
    AxisSequence P ht hr L lift Z where
  S := D.S
  large := D.large
  data n h := (D.data n h).normalize (Z.phase (L.φ n))

def Supply (b : J → ℕ → ℂ) (P : Panels C gy) (L : OrthogonalLimit V η)
    (lift : V →ₗ[ℂ] HolOne bx) (T : ∀ n, Turns s (n+k)) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, ∀ hr : t < P.radius,
    ∃ D : RawSequence (b := b) P ht hr L lift T, ∀ Z : Alignment s b k T, (D.normalize Z).Covered


variable {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]

theorem chart_limits (hx : gx.Kahler) (read : E ≃ₗ[ℂ] PoleForm hi bx by')
    (hread : ∀ Q : ResidueStalks.Patch i bx by', PoleChart.PointRead hi Q read)
    (conn : ∀ j, IsConnected (O j : Set Y))
    (hb : ∀ j, LocalRate s j (b j))
    (T : ∀ n, Turns s (n+k))
    (hl : ∀ j x, x ∈ O j → Tendsto (fun n => (T n).log j x) atTop (𝓝 0))
    (h : Supply b P L lift T)
    {u : ℕ → E} {σ : E} (hu : Tendsto u atTop (𝓝 σ))
    (hc : ∀ᶠ n in atTop, ClosedAt (hi := hi) hx (read ∘ u) lift L n) :
    P.ChartLimits L (read ∘ u) (read σ) := by
  obtain ⟨ref,_⟩ := Opens.mem_iSup.mp (show Classical.arbitrary Y ∈ ⨆ j, O j by
    rw [F.cover]; trivial)
  obtain ⟨Z⟩ := align hb T conn hl ref
  filter_upwards [h] with t hh
  intro ht hr
  obtain ⟨D,hD⟩ := hh ht hr
  refine ⟨(D.normalize Z).seq hx (read ∘ u) hb hc,
    (D.normalize Z).coefficients hx (read ∘ u) hb hc hl (read σ) ?_⟩
  intro x hx'
  obtain ⟨B⟩ := hD Z x hx'
  exact ⟨B,PoleChart.numerator_limit hi B.R B.j read (hread B.R) B.compact
    (B.sub.trans B.geometry.1) hu⟩

end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.RawSequence.normalize
#print axioms KT3.SerreRestriction.StepTwo.chart_limits
