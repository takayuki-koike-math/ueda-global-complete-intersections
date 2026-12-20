import PanelMixedLimit
import PanelFixedValue

/-! # Comparing the fixed-radius Stokes identity with the residue limit -/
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
set_option maxHeartbeats 1050000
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

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


open LaurentFamily.Transverse
variable [SecondCountableTopology X] (α : Test bx) (a : PoleForm hi bx by')
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (b : ℕ → G) (l : G)

/-- The two convergences of the regularized forms at a fixed radius.
The limiting pole is the extension constructed from the residue patches. -/
def Realized (hs : 0 < s) (hr : s < P.radius) : Prop :=
  letI := bx.charted
  letI := bx.real ∞
  ∃ (S : FixedTube G b) (h : S.F = P.innerTube hs hr),
    scalarForm (centers bx) α = S.readAlpha h l ∧
      (S.withXi h (PoleChart.extension hi gx a hs)).Converges

variable [FiniteDimensional ℝ G] (hb : ∀ n, 0 < ‖b n‖)
    (hl : Tendsto (fun n => ‖b n‖⁻¹ • b n) atTop (𝓝 l))

include hb hl in
theorem fixed_zero (hs : 0 < s) (hr : s < P.radius)
    (hS : P.Realized α a b l hs hr) : P.interiorValue a α s = 0 := by
  obtain ⟨S,h,he,hc⟩ := hS
  let S' := S.withXi h (PoleChart.extension hi gx a hs)
  have hz := (S'.toTubeStokes hc).boundary_zero hb hl
  rw [S'.eval_eq hc] at hz
  rw [interiorValue,dite_eq_left (show 0 < s ∧ s < P.radius from ⟨hs,hr⟩)]
  exact (P.value_inner_of_read hs hr S h l a α he).symm.trans hz

variable [T2Space Y] [SecondCountableTopology Y]

include hb hl in
theorem step_three (v : HolOne by') (hv : P.ProjectedAtZero α v)
    (hy : gy.Kahler) (θ : dualCycle by') (hθ : trace hi a = θ.val)
    (hp : testFirst gy (antiCycle gy hy v) θ = 1)
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, ∀ hr : t < P.radius,
      P.Realized α a b l ht hr) : False := by
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), P.interiorValue a α t = 0 := by
    filter_upwards [hS,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds P.pos)] with t h ht hr
    exact P.fixed_zero α a b l hb hl ht hr (h ht hr)
  have h := P.interiorValue_mixed_normalized α a v hv hy θ hθ hp
  exact SerreTube.factor_ne (tendsto_nhds_unique (h.congr' hz) tendsto_const_nhds)

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.fixed_zero
#print axioms KT3.SerreRestriction.NormalCover.Panels.step_three
