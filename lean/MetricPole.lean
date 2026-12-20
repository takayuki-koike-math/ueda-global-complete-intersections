import MetricPoleChart

/-! # A smooth extension realizing the pole on the entire closed exterior -/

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
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open LaurentFamily
variable (gy : Fundamental.Metric by') (u : HolOne bx) (a : PoleForm hi bx by')
    {P : Normal.Patch Y (q+1)} {t : ℝ}
    (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y) (hp : 0 < t) (hr : t < bound hi gx by')


open ANNS.ChartTangentMaps

open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace MetricRead
variable {hi gx gy U hU hp hr}
    (R : MetricRead hi gx gy U hU hp hr P) (y : Y) (l : ℝ)
    (Q : ResidueStalks.Patch i bx by')
    (hm : sphere gx by' R.V t (y,l) ∈ Q.U)
    (ht : Q.gradient (sphere gx by' R.V t (y,l)) Q.w ≠ 0)

def ExtendsPole (a : PoleForm hi bx by')
    (ξ : TubeTest R.measured.F.C R.measured.F.K (2*(q+1))) : Prop :=
  ∀ {j z} (K : PolarRead hi gx gy (residueComplex hi bx by') R.measured.charts j z), K.Plain →
    (R.measured.F.C.chart j).symm z ∈ {x | 0 ≤ radius hi gx by' x - t} →
      coordinate (R.measured.F.C.chart j) (scalarForm R.measured.F.C ξ.val) =ᶠ[𝓝 z] K.poleValue a

omit [T2Space Y] in
theorem extend_pole :
    ∃ ξ : TubeTest R.measured.F.C R.measured.F.K (2*(q+1)), R.ExtendsPole a ξ := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  have hc : IsClosed {x | 0 ≤ radius hi gx by' x - t} :=
    isClosed_le continuous_const (T.radius_continuous.sub continuous_const)
  apply pole_extension (C := R.measured.charts) (S := residueComplex hi bx by') a hc
  · rintro _ hx ⟨y,rfl⟩
    change 0 ≤ T.radius (i.val.base y) - t at hx
    rw [T.radius_image] at hx
    exact hp.not_ge (sub_nonneg.mp hx)
  · intro x _
    obtain ⟨k,z,L,hL,he⟩ := R.measured_at x
    exact ⟨k,z,L.read,hL,he⟩

def extension : TubeTest R.measured.F.C R.measured.F.K (2*(q+1)) :=
  Classical.choose (R.extend_pole a)

omit [T2Space Y] in
theorem extendsPole : R.ExtendsPole a (R.extension a) :=
  Classical.choose_spec (R.extend_pole a)

variable {a} {ξ : TubeTest R.measured.F.C R.measured.F.K (2*(q+1))}

include hm ht in
omit [T2Space Y] in
theorem pole_on_sphere (hξ : R.ExtendsPole a ξ) :
    coordinate (R.measured.F.C.chart (R.j y l)) (scalarForm R.measured.F.C ξ.val)
      (R.measured.y y l) =
      (Atlas.extend (eqn Q.a) (sphere gx by' R.V t (y,l)))⁻¹ •
        left (Q.differential (sphere gx by' R.V t (y,l)) (R.shift y l Q hm))
          (Q.divided hi (sphere gx by' R.V t (y,l)) (R.shift y l Q hm) a) := by
  let K := R.patchFaceRead y l Q hm ht
  refine (hξ K.K K.plain (R.on_boundary y l)).self_of_nhds.trans ((K.pole_eq a).trans ?_)
  change (Atlas.extend (eqn Q.a) ((R.measured.F.C.chart (R.j y l)).symm (R.measured.y y l)))⁻¹ •
    left (Q.differential ((R.measured.F.C.chart (R.j y l)).symm (R.measured.y y l))
      (R.shift y l Q hm))
      (Q.divided hi ((R.measured.F.C.chart (R.j y l)).symm (R.measured.y y l))
        (R.shift y l Q hm) a) = _
  rw [R.sphere_point]

end MetricRead
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.MetricRead.extend_pole
#print axioms KT3.SerreRestriction.MetricRead.extendsPole
#print axioms KT3.SerreRestriction.MetricRead.pole_on_sphere
