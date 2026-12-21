import AxisSequence
import LaurentTailLimits
import CompactPullback

/-! # Windows in the two relative compact sets used by the integrals -/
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

namespace AxisSequence
variable (D : AxisSequence P ht hr L lift Z)

open ANNS.ManifoldFormMaps


structure Window (x : X) where
  j : chartIndex bx
  R : ResidueStalks.Patch i bx by'
  W : AdaptedLaurent F (H (q+1+1))
  source : x ∈ (PoleChart.chosen bx j).source
  active : W.k ∈ W.active
  shared : ∀ l ∈ W.active, W.origin ∈ O l
  K : Set (H (q+1+1))
  nhds : K ∈ 𝓝 (PoleChart.chosen bx j x)
  compact : IsCompact K
  sub : K ⊆ W.U
  discs : ∀ l ∈ W.active, W.DiscCover l K
  larger : Set (H (q+1+1))
  incl : K ⊆ larger
  bounded : IsCompact larger
  convex : Convex ℝ larger
  withinChart : larger ⊆ W.U
  center : axis i j W ∈ larger
  fixed : D.stable j R W

def Covered : Prop := ∀ x ∈ (P.innerTube ht hr).Ω, Nonempty (D.Window x)

namespace Window
variable {D} {x : X} (B : D.Window x)

omit [SecondCountableTopology X] in
theorem geometry :
    B.W.U ⊆ PoleChart.T B.R B.j ∧
    (∀ z ∈ B.W.U, z ∈ B.W.V ↔ (PoleChart.chosen bx B.j).symm z ∉ range (i.val.base : Y → X)) ∧
    ∀ z ∈ B.W.V, B.W.w B.W.k (B.W.z z) = PoleChart.denom B.R B.j z := by
  obtain ⟨n,h,r,hj,hR,hW⟩ := B.fixed.exists
  rw [← hj,← hR,← hW]
  let l := (D.data n h).patch r
  exact ⟨l.sub,l.regular,l.eqn⟩

def part (Z : Set X) := B.K ∩ (PoleChart.chosen bx B.j).symm ⁻¹' Z

omit [SecondCountableTopology X] in
theorem part_compact {U : Set X} (hU : IsClosed U) : IsCompact (B.part U) := by
  have hc := (PoleChart.chosen bx B.j).symm.continuousOn.mono
    (show B.K ⊆ (PoleChart.chosen bx B.j).target from fun _ hz => (B.geometry.1 (B.sub hz)).1)
  let : CompactSpace B.K := isCompact_iff_compactSpace.mp B.compact
  have h := (hU.preimage (continuousOn_iff_continuous_domRestrict.mp hc)).isCompact.image
    (continuous_subtypeVal (p := fun z => z ∈ B.K))
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩⟩

abbrev boundary := B.part (P.innerTube ht hr).D.boundary
abbrev interiorSet := B.part (P.innerTube ht hr).Ω

omit [SecondCountableTopology X] in
theorem outside : B.boundary ⊆ B.W.V := by
  intro z hz
  exact (B.geometry.2.1 z (B.sub hz.1)).mpr (P.no_pole_on_boundary ht hr _ hz.2)

theorem extension (a : PoleForm hi bx by') :
    letI := bx.charted
    letI := bx.real ∞
    let c := PoleChart.chosen bx B.j
    EqOn (coordinate c (scalarForm (centers bx) (PoleChart.extension hi gx a ht).val))
      (fun z => (B.W.w B.W.k (B.W.z z))⁻¹ • PoleChart.numerator hi B.R B.j a z) B.boundary := by
  let := bx.charted
  let := bx.real ∞
  intro c z hz
  have hT := B.geometry.1 (B.sub hz.1)
  have hd : c.symm z ∈ domain B.R B.j := ⟨c.map_target hT.1,hT.2⟩
  have he : (P.innerTube ht hr).D.boundary = {y : X | radius hi gx by' y = t} :=
    innerBoundary hi gx by' P.patchU P.patchU_mem ht (hr.trans_le P.bound_le)
  have h : c.symm z ∈ (P.innerTube ht hr).D.boundary := hz.2
  rw [he] at h
  have hh := (PoleChart.extension_germ hi gx a ht B.R B.j hd
    (show t ≤ radius hi gx by' (c.symm z) from le_of_eq (Eq.symm h))).eq_of_nhds
  dsimp only
  rw [B.geometry.2.2 z (B.outside hz),← c.right_inv (show z ∈ c.target from hT.1)]
  exact hh

end Window
end AxisSequence
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.Window.geometry
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.Window.part_compact
#print axioms KT3.SerreRestriction.StepTwo.AxisSequence.Window.extension
