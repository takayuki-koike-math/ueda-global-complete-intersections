import PointedFrames

/-! # The normalized subsequence with its twisted Dolbeault representatives -/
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
set_option maxHeartbeats 2500000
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

structure AtlasSequence where
  S : Set ℕ
  large : S ∈ (atTop : Filter ℕ)
  data : ∀ n ∈ S, PointedAtlas hi gx s b (L.φ n + k) gy (L.b (L.φ n))
    (lift (L.parameter n)) (P.innerTube ht hr).Ω

variable {P ht hr L lift k s b}
    (hx : gx.Kahler) (f : ℕ → PoleForm hi bx by')

def ClosedAt (lift : V →ₗ[ℂ] HolOne bx) (L : OrthogonalLimit V η) (n : ℕ) : Prop :=
  (dualPresentation (idealBundle hi bx by')).dbar ⊤ (q+1+1) q (f n) =
    (AntiParameter.ofKahler (idealBundle hi bx by') gx hx lift).wedge (q+1+1) q (L.parameter n) (f n)

def AtlasSequence.realize (hb : ∀ j, LocalRate s j (b j))
    (D : AtlasSequence s b P ht hr L lift k) (hc : ∀ᶠ n in atTop, ClosedAt hx f lift L n) :
    P.Sequence ht hr (L.b ∘ L.φ) f where
  S := D.S ∩ {n | ClosedAt hx f lift L n}
  large := inter_mem D.large hc
  chart n h := (D.data n h.1).assemble.input (f n) P ht hr hx lift (L.parameter n) hb h.2

variable {E : Type} [TopologicalSpace E] (u : ℕ → E) (σ : E)

def Estimates (P : Panels C gy) (a : PoleForm hi bx by')
    (L : OrthogonalLimit V η) (lift : V →ₗ[ℂ] HolOne bx)
    (hb : ∀ j, LocalRate s j (b j)) (k : ℕ)
    (hc : ∀ᶠ n in atTop, ClosedAt hx f lift L n) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, ∀ hr : t < P.radius,
    ∃ D : AtlasSequence s b P ht hr L lift k,
      P.Estimated ht hr f a u σ L (D.realize hx f hb hc)

theorem of_estimates
    (hb : ∀ j, LocalRate s j (b j))
    (hc : ∀ᶠ n in atTop, ClosedAt hx f lift L n)
    (he : Estimates hx f u σ P a L lift hb k hc) :
    P.StepTwo u σ L a (holomorphic gy L.v) := by
  apply P.stepTwo_of_sequence f a u σ L
  filter_upwards [he] with t h
  intro ht hr
  obtain ⟨D,hD⟩ := h ht hr
  exact ⟨D.realize hx f hb hc,hD⟩

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.AtlasSequence.realize
#print axioms KT3.SerreRestriction.StepTwo.of_estimates
