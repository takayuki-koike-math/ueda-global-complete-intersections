import RawLimits
import TwistedNative

/-! # The local limit theorem applied to the native ANNS space of forms -/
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
set_option maxHeartbeats 690000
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

open HolBundle.Presentation
variable [MeasurableSpace X] [BorelSpace X]
    (g : (CanonicalDual.dualPresentation (idealBundle hi bx by')).Metric)
    (D₀ : FormTopology.Cover (CanonicalDual.dualPresentation (idealBundle hi bx by')))

include g in
theorem native_limits (hx : gx.Kahler)
    (conn : ∀ j, IsConnected (O j : Set Y))
    (hb : ∀ j, LocalRate s j (b j))
    (T : ∀ n, Turns s (n+k))
    (hl : ∀ j x, x ∈ O j → Tendsto (fun n => (T n).log j x) atTop (𝓝 0))
    (h : Supply b P L lift T)
    {u : ℕ → D₀.Global (q+1+1) q} {σ : D₀.Global (q+1+1) q}
    (hu : Tendsto u atTop (𝓝 σ))
    (hc : ∀ᶠ n in atTop, ClosedAt (hi := hi) hx (D₀.readForm (q+1+1) q ∘ u) lift L n) :
    P.ChartLimits L (D₀.readForm (q+1+1) q ∘ u) (D₀.readForm (q+1+1) q σ) := by
  let : T2Space (D₀.Global (q+1+1) q) := (NativeDolbeault.stage gx g D₀ q).t2Space
    (NativeDolbeault.stage_continuous gx g D₀ q)
  exact chart_limits (P := P) (L := L) (lift := lift) hx (D₀.readForm (q+1+1) q)
    (fun Q => PoleChart.pointRead_cover hi Q D₀) conn hb T hl h hu hc

end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.native_limits
