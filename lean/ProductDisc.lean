import ProductExtensionRay
import ProductInput
import ProductNumerator

/-! # Reading the overlap estimate along the actual normal discs -/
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
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}

    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)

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
variable {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

open AnalyticGeometry.Adjunction
open Descent.Frame
variable {V W : Opens X} {x : X}

open Asymptotics

open KT3.Primitive
variable {n : ℕ} {N : Edges O Torus}

namespace ProductCover
variable (P : ProductCover i O n)
open DivisorSystem

variable {cov : iSup O = ⊤} {V : J → Set Y}

variable {p : Y} {j k : J}

theorem ray_tendsto (hj : p ∈ O j) :
    Tendsto (P.ray j p) (𝓝 0) (𝓝 (show X from i.val.base p)) := by
  rw [← P.ray_zero hj]
  exact (P.ray_cont hj).tendsto

theorem ray_read (hj : p ∈ O j) : ∀ᶠ z in 𝓝 (0 : ℂ),
    P.projectBase j (P.ray j p z) = p ∧ P.w j (P.ray j p z) = z := by
  filter_upwards [P.ray_coords hj,(P.ray_tendsto hj).eventually ((P.W j).isOpen.eventually_mem
    ((P.trace j p).mpr hj))] with z hz hx
  have first : (Slice.blocks n 1 (P.c j (P.ray j p z))).1 = P.d j p := congrArg Prod.fst hz
  exact ⟨(congrArg (P.d j).symm first).trans ((P.d j).left_inv (P.sub j hj)),
    (P.last j _ hx).trans (congrArg Prod.snd hz)⟩

theorem ray_order (hj : p ∈ O j) :
    Tendsto (P.ray j p) (𝓝[≠] (0 : ℂ))
      (𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(P.ray_tendsto hj).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [(P.ray_read hj).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hn
  exact show P.w j (P.ray j p z) ≠ 0 from fun h => hn (hz.2.symm.trans h)

theorem ray_ratio (hj : p ∈ O j) (hk : p ∈ O k) :
    ∀ᶠ z in 𝓝 (0 : ℂ), P.w k (P.ray j p z) = z * P.factor j k (P.ray j p z) := by
  filter_upwards [P.ray_read hj,(P.ray_tendsto hj).eventually (op_eq (P.frame j) (P.frame k)
    ((P.trace j p).mpr hj) ((P.trace k p).mpr hk))] with z hz he
  exact he.trans ((mul_comm _ _).trans (congrArg (· * P.factor j k (P.ray j p z)) hz.2))

variable {P}
namespace Datum
variable (D : P.Datum cov)

theorem restrict_order (hj : p ∈ O j) (hk : p ∈ O k) :
    (fun z => transition D.edge j k p *
      value D.ν D.coeff k (P.projectBase k (P.ray j p z)) (z * P.factor j k (P.ray j p z))
      - value D.ν D.coeff j p z) =O[𝓝[≠] (0 : ℂ)] (fun z => z) := by
  have h := P.truncate D.ν D.v D.s D.hol D.pole hj hk (transition D.edge j k p)
    (D.overlap j k p hj hk)
  refine (h.comp_tendsto (P.ray_order hj)).congr' ?_ ?_
  · filter_upwards [(P.ray_read hj).filter_mono nhdsWithin_le_nhds,
      (P.ray_ratio hj hk).filter_mono nhdsWithin_le_nhds] with z hz hr
    simp only [Function.comp_apply,sectionTerm,hz.1,hz.2,hr]
    rfl
  · filter_upwards [(P.ray_read hj).filter_mono nhdsWithin_le_nhds] with z hz
    exact hz.2

def geom (hN : P.Normalized N) (hj : p ∈ O j) (hk : p ∈ O k) :
    GeometricOverlap D.edge N D.ν D.coeff j k p where
  base := P.projectBase k ∘ P.ray j p
  L := P.factor j k ∘ P.ray j p
  base_zero := by rw [Function.comp_apply,P.ray_zero hj,P.retract hk]
  base_cont := by
    apply ContinuousAt.comp _ (P.ray_cont hj)
    rw [P.ray_zero hj]
    exact (P.regular ((P.trace k p).mpr hk)).1
  normal := by rw [Function.comp_apply,P.ray_zero hj,hN j k p hj hk]
  ratio_cont := by
    apply ContinuousAt.comp _ (P.ray_cont hj)
    rw [P.ray_zero hj]
    have hv : AX.Good (P.factor j k) (i.val.base p) :=
      Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _
        ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩
    exact hv.continuousAt
  glue := D.restrict_order hj hk

end Datum
end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ray_tendsto
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ray_read
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ray_order
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ray_ratio
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Datum.restrict_order
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Datum.geom
