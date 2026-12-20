import PatchGenerator
import NormalWord
import GeometricTubes

/-! # Residue of the actual holomorphic generator, in the normalized pole frame -/

open CategoryTheory TopologicalSpace Opposite Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000


namespace KT3.ResidueStalks
open KT3.SerreTube KT3.DolbeaultExt KT3.SerreRestriction KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (P : Patch i bx by') {y : Y} (hy : i.val.base y ∈ P.U)
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : E ≃L[ℝ] H (q+1+1)) (M : B ≃L[ℝ] H (q+1))


open KT3.LaurentFamily.Transverse
open AnalyticGeometry.Adjunction ANNS.ScalarExteriorProduct
namespace Patch

variable [ConnectedSpace Y]

def conormal (y : Y) : H (q+1+1) →L[ℂ] ℂ :=
  grad bx P.q (Atlas.extend (eqn P.a)) (i.val.base y)

def blade (y : Y) := NormalWord.normal (P.conormal y)

theorem generatorRule :
    GeneratorRule hi (P.D hy M) (P.J hy L) (P.poleFrame hi) le_rfl (P.blade y) := by
  let l := P.conormal y
  let t := mapD bx by' i.val.base P.p P.q y
  have hn : l ≠ 0 := fun h => P.transverse y hy (DFunLike.congr_fun h P.w)
  obtain ⟨α,hα⟩ := NormalWord.exists_rows l hn
  obtain ⟨γ,hγ,he⟩ := NormalWord.normalized l α t hα
  have hv : matrix (P.D hy M) (P.J hy L) = NormalWord.tangent t :=
    (NormalWord.tangent_eq t).symm
  have hz := Global.df_first hi P le_rfl (P.holGenerator hi) ⟨y,hy⟩ α
    (NormalWord.rows l α).det⁻¹
    ((P.numerator_one hi ⟨_,hy⟩).trans (mul_inv_cancel₀ hα).symm)
  refine ⟨NormalWord.normal_type l,γ,hγ,?_⟩
  rw [P.image_point hi hy L M,hv,he]
  exact congrArg (· • topWord (q+1)) hz

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y] in
theorem read_normal (y : Y) (v : E) :
    oneToLinear (readAlt L 1 (P.blade y)) v = P.conormal y (L v) := by
  rw [oneToLinear_apply,readAlt,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact NormalWord.realize_normal _ _

include hy in
omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y] in
theorem transverse_vector :
    oneToLinear (readAlt L 1 (P.blade y)) (L.symm P.w) ≠ 0 := by
  rw [P.read_normal L,L.apply_symm_apply]
  exact P.transverse y hy

include hi in
omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y] in
theorem horizontal_vector (v : B) :
    oneToLinear (readAlt L 1 (P.blade y))
      (DisplayRead.tangent i (P.D hy M) (P.J hy L) v) = 0 := by
  have ht : L (DisplayRead.tangent i (P.D hy M) (P.J hy L) v) =
      mapD bx by' i.val.base P.p P.q y (M v) :=
    DisplayRead.tangent_apply i (P.D hy M) (P.J hy L) v
  rw [P.read_normal L,ht]
  exact Volume.annihilate bx by' (immersion hi).regular (P.domain hy) (P.sourceX hy)
    (Atlas.extend_good (eqn P.a) hy) (zero_eventually y hy P.a) (M v)

end Patch
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.Patch.generatorRule
#print axioms KT3.ResidueStalks.Patch.transverse_vector
#print axioms KT3.ResidueStalks.Patch.horizontal_vector
