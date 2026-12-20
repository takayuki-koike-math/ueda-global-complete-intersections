import PoleBranches
import ResiduePatchCover

/-! # Smooth realizations of residue-chart forms on closed subsets of X -/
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
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover ANNS.ChartTangentMaps
variable (Q R : ResidueStalks.Patch i bx by') (j k : chartIndex bx)
  {x : X} {z : H (q+1+1)}
variable (a : PoleForm hi bx by')

abbrev TestForm (bx : AX.Pure (q+1+1)) (n : ℕ) :=
  letI := bx.charted
  letI := bx.real ∞
  TubeTest (centers bx) (CompactExhaustion.choice X) n

include hi in
/-- Cut off outside a neighbourhood of the specified closed set. The
coordinate conclusion is an equality of germs, including boundary points. -/
theorem realize [Nonempty Y] {n : ℕ}
    (B : letI := bx.charted
         ResidueStalks.Patch i bx by' × chartIndex bx → LocalBranch (H (q+1+1)) X n)
    (hc : letI := bx.charted; ∀ Q j, (B (Q,j)).c = chosen bx j)
    (hg : letI := bx.charted
          ∀ r s, (B r).Agrees (B s))
    {Λ : Set X} (hΛ : IsClosed Λ)
    (hm : letI := bx.charted
          ∀ Q j {x}, x ∈ domain Q j → x ∈ Λ → (B (Q,j)).At x) :
    letI := bx.charted
    letI := bx.real ∞
    ∃ ξ : TestForm bx n, ∀ Q j {x}, x ∈ domain Q j → x ∈ Λ →
      coordinate ((centers bx).chart j) (scalarForm (centers bx) ξ.val)
        =ᶠ[𝓝 ((centers bx).chart j x)] (B (Q,j)).value := by
  let := bx.charted
  let := bx.real ∞
  let U := { x : X | ∃ r, (B r).At x }
  have hu : IsOpen U := by
    rw [show U = ⋃ r, {x : X | (B r).At x} by ext; simp [U]]
    exact isOpen_iUnion fun r =>
      (B r).c.continuousOn.isOpen_inter_preimage (B r).c.open_source (B r).openT
  have hs : Λ ⊆ U := by
    intro x hx
    obtain ⟨Q,hQ⟩ := ResidueStalks.Patch.exists_at hi bx by' x
    obtain ⟨j,hj⟩ := (centers bx).modelCover.covers x
    exact ⟨(Q,j),hm Q j ⟨hj,hQ⟩ hx⟩
  obtain ⟨ξ,hgerm⟩ := cutoff_extension (centers bx) (CompactExhaustion.choice X) hΛ
    hu hs (LocalBranch.glue B)
    (fun j _ hy hx => LocalBranch.smooth_glue B hg ((centers bx).chart j)
      ((centers bx).modelCover.chart_smooth j) hy hx)
  refine ⟨ξ,?_⟩
  intro Q j x hx h
  have h' := LocalBranch.germ B hg (Q,j) (hm Q j hx h).2
  rw [hc Q j] at h'
  exact (hgerm j _ (((centers bx).chart j).map_source hx.1)
    (Set.mem_of_eq_of_mem (((centers bx).chart j).left_inv hx.1) h)).trans h'

variable [CompactSpace Y] [ConnectedSpace Y] {s : ℝ}

/-- The meromorphic form itself is smooth on the closed exterior of every
positive radius tube, without choosing a family of boundary charts. -/
theorem exists_extension (hs : 0 < s) :
    letI := bx.charted
    letI := bx.real ∞
    ∃ ξ : TestForm bx (2*(q+1)), ∀ Q j {x}, x ∈ domain Q j → s ≤ radius hi gx by' x →
      coordinate ((centers bx).chart j) (scalarForm (centers bx) ξ.val)
        =ᶠ[𝓝 ((centers bx).chart j x)] value hi Q j a := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let D := metricTube hi gx by'
  have hc : IsClosed {x | s ≤ radius hi gx by' x} := isClosed_le continuous_const D.radius_continuous
  refine realize (by' := by') hi (fun r => branch hi r.1 r.2 a) (fun _ _ => rfl)
    (fun r l => agrees hi r.1 l.1 r.2 l.2 a) hc ?_
  intro Q j x hx h
  refine ⟨hx.1,memT Q j hx,?_⟩
  change denom Q j (chosen bx j x) ≠ 0
  rw [denom, Function.comp_apply,(chosen bx j).left_inv hx.1]
  apply MovingChart.equation_ne hi Q hx.2
  rintro ⟨y,rfl⟩
  change s ≤ D.radius (i.val.base y) at h
  rw [D.radius_image] at h
  exact hs.not_ge h

def extension (hs : 0 < s) : TestForm bx (2*(q+1)) :=
  Classical.choose (exists_extension hi gx a hs)

theorem extension_germ (a : PoleForm hi bx by') (hs : 0 < s)
    (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    (hx : x ∈ domain Q j) (hρ : s ≤ radius hi gx by' x) :
    letI := bx.charted
    letI := bx.real ∞
    coordinate ((centers bx).chart j) (scalarForm (centers bx) (extension hi gx a hs).val)
      =ᶠ[𝓝 ((centers bx).chart j x)] value hi Q j a :=
  Classical.choose_spec (exists_extension hi gx a hs) Q j hx hρ

theorem extension_at (a : PoleForm hi bx by') (hs : 0 < s)
    (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    (hx : x ∈ domain Q j) (hρ : s ≤ radius hi gx by' x) :
    letI := bx.charted
    letI := bx.real ∞
    coordinate ((centers bx).chart j) (scalarForm (centers bx) (extension hi gx a hs).val)
      ((centers bx).chart j x) =
        (Atlas.extend (eqn Q.a) x)⁻¹ • Q.coefficient hi x (linear Q j x) a :=
  (extension_germ hi gx a hs Q j hx hρ).eq_of_nhds.trans (value_eq hi Q j a hx)

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.realize
#print axioms KT3.SerreRestriction.PoleChart.exists_extension
#print axioms KT3.SerreRestriction.PoleChart.extension
#print axioms KT3.SerreRestriction.PoleChart.extension_germ
#print axioms KT3.SerreRestriction.PoleChart.extension_at
