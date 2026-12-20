import MetricRead

/-! # The metric tube with local panels suffices for the Serre comparison -/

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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


open ANNS.ChapterIII.ComplexTangent
open LaurentFamily LaurentFamily.Transverse


def MetricTubes : Prop :=
  ∀ (a : PoleForm hi bx by'),
    (∃ w : dualCycle bx, (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
      derivative hi bx by' a) →
    ∀ u, ∃ (P : Normal.Patch Y (q+1)) (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y),
      (∀ y, ∃ R : CenterChart (bx := bx) (i := i) gy P y, R.last hi a u) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (hp : 0 < t) (hr : t < bound hi gx by'),
        ∃ R : MetricRead hi gx gy U hU hp hr P, R.readings u a

theorem MetricTubes.geometric (G : MetricTubes hi gx gy) :
    GeometricTubes hi gx gy := by
  intro a ha u
  obtain ⟨P,U,hU,hc,he⟩ := G a ha u
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  refine ⟨radius hi gx by',P,T.radius_continuous,fun _ h => T.positive h,T.radius_image,?_,?_⟩
  · intro y
    obtain ⟨R,h⟩ := hc y
    exact ⟨R.fiber hi a u h⟩
  filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds T.pos)] with t hh hp hr
  obtain ⟨R,h₁,h₂⟩ := hh hp hr
  rw [show outside (radius hi gx by') t = {x | 0 ≤ radius hi gx by' x - t} from
    Set.ext fun x => by simp only [outside,Set.mem_ofPred_eq,sub_nonneg]]
  exact ⟨R.measured,h₁,fun x l => ⟨R.on_boundary x l,h₂ x l⟩⟩

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.MetricTubes.geometric
