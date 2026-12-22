import FlatGaugeOperators
import ANNS.ChapterIII.FiberUnitaryPowers

/-! # Lemma 2.2 in dimension zero

The cotangent fibres vanish, so the only harmonic parameter is zero.
With the zero potential the two operators have unit multiplier and
zero correction terms.
-/

open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterII ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open HolBundle HolBundle.Presentation Dolbeault ComplexTangent
open ScalarForms (line)
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8100
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Deformation
noncomputable section
open LaurentFamily Step2Flat

variable {X : TopCat.{0}} {A : Atlas X} {b : A.Pure 0} {J : Type}

theorem point_zero [T2Space X] [CompactSpace X] (g : Fundamental.Metric b)
    (a : KahlerOne.Space g) : a = 0 := by
  apply (KahlerOne.holomorphic g).injective
  apply Subtype.ext
  funext x
  let L := (Tangent.cotangent b).data
  obtain ⟨j,hj⟩ := L.cover x.val
  apply (L.frameEquiv j x.val hj).injective
  exact Subsingleton.elim _ _

def zeroPotential (W : J → Opens X) : Potential W where
  p _ _ := 0
  loc _ _ := IsLocallyConstant.const _

theorem zero_class {W : J → Opens X} (cov : iSup W = ⊤) :
    onClass X turn (Cech.classOf cov (zeroPotential W).edge (zeroPotential W).closed) = 0 := by
  have h : (zeroPotential W).edge = 0 := by
    funext t
    apply Subtype.ext
    funext y
    exact sub_self (0 : ℝ)
  have hc : Cech.classOf cov (zeroPotential W).edge (zeroPotential W).closed = 0 :=
    (FiberExpansion.class_congr cov h).trans (Cech.class_zero cov ℝ)
  rw [hc,map_zero]

def PointFormulas (b : A.Pure 0) (W : J → Opens X) : Prop :=
  (∀ j t y, y ∈ W j → y ∈ (b.coord t).source →
    let z := b.coord t y
    let u := fun w => Complex.exp
      (HodgeGauge.factor * ((zeroPotential W).p j ((b.coord t).symm w) : ℂ))
    ∀ (k : ℕ) (α : H 0 → Step2Flat.Form (H 0) k),
      DifferentiableAt ℝ α z →
      extDeriv (fun w => u w • α w) z =
        u z • (extDeriv α z + left (0 : Step2Flat.Form (H 0) 1) (α z))) ∧
  (∀ j (c : (line A).Display), c.base ≤ W j → ∃ u : Scalar c.domain,
    (∀ z ∈ c.domain, u.val z = Complex.exp
      (HodgeGauge.factor * ((zeroPotential W).p j (c.e.symm z) : ℂ))) ∧
    ∀ α : WithFrame.Local c.domain,
      onForms c.domain .anti (scalar c.domain u * α) =
        scalar c.domain u * (onForms c.domain .anti α + 0 * α))

theorem point_formulas (b : A.Pure 0) (W : J → Opens X) : PointFormulas b W := by
  constructor
  · intro j t y _ _ z u k α _
    have hz : left (0 : Step2Flat.Form (H 0) 1) (α z) = 0 := by
      simp only [left_eq,← ScalarExteriorProduct.wedgeCLM_apply,map_zero,smul_zero]
    simp only [u,zeroPotential,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,hz,
      add_zero]
  · intro j c _
    refine ⟨1,?_,?_⟩
    · intro z hz
      simp only [zeroPotential,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      exact one_value hz
    · intro α
      rw [map_one,one_mul,one_mul,zero_mul,add_zero]

end
end KT3.CI.Deformation

#print axioms KT3.CI.Deformation.point_zero
#print axioms KT3.CI.Deformation.zero_class
#print axioms KT3.CI.Deformation.point_formulas
