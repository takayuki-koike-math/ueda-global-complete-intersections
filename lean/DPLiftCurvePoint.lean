import DPLiftCurve
import SliceIdealLine
import ANNS.ChapterIII.CurvePointClass

/-! # §2.1. The class of a section with one simple zero -/

open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section

open AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open Descent Descent.Frame KT3.IdealSequence

variable {Y : TopCat.{0}} {A : Atlas Y} {q : Y} {M : Modules.Mod A.object.space.toRingedSpace}
    {T : Opens Y} [T2Space Y] [SecondCountableTopology Y]

theorem point_of_zero (b : A.Pure 1) (hM : Modules.Invertible M)
    (s : Fin 1 → sec M ⊤)
    (hz : ∀ (U : Opens Y) (a : Descent.Frame M U) (y : Y), y ∈ U →
      (components s a y = 0 ↔ y = q))
    (a : Descent.Frame M T) (ha : q ∈ T)
    (hd : Function.Surjective (fderiv ℂ (components s a ∘ (b.coord q).symm)
      (b.coord q q))) :
    lineClass M hM = pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  have hs : ∀ p : ({q} : Set Y), ∃ w : Y → H 1, A.Good w p.val ∧
      (∀ᶠ y in 𝓝 p.val, y ∈ ({q} : Set Y) ↔ w y = 0) ∧
      Function.Surjective (fderiv ℂ (w ∘ (b.coord p.val).symm)
        (b.coord p.val p.val)) := by
    intro p
    rw [show p.val = q from p.property]
    exact ⟨components s a,components_good s a ha,
      (T.isOpen.eventually_mem ha).mono fun y hy => (hz T a y hy).symm,hd⟩
  obtain ⟨g,hg⟩ := slice_submanifold b (show 1 = 0 + 1 from rfl) isClosed_singleton hs
  let Z := TopCat.of ({q} : Set Y)
  let B : Atlas Z := g.atlas
  let j : B.object ⟶ A.object := g.inclusionMap
  have htr : IsTransverse (A := B) j (n := 0) b s := by
    intro y
    have he : j.val.base y = q := y.property
    rw [he]
    exact ⟨T,a,ha,(hz T a q ha).mpr rfl,hd⟩
  have hno : NoOtherZeros (A := B) j s :=
    fun y U e hy hy' => ⟨⟨q,rfl⟩,((hz U e y hy).mp hy').symm⟩
  have he : KT3.IdealSequence.defining j = vanishing A.object {q} := by
    have hr : Set.range j.val.base = ({q} : Set A.object.space) := by
      ext y
      exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩
    unfold KT3.IdealSequence.defining
    rw [hr]
  let D := pointDivisor A.manifold (A.pure_iff.mpr b) q
  have hi : KT3.IdealSequence.sheaf j ≅ Cartier.Twist.sheaf D⁻¹ :=
    eqToIso (congrArg DefiningIdeal.asModule (he.trans
      (ideal_point A.manifold (A.pure_iff.mpr b) q).symm)) ≪≫
        idealIso (effective_point A.manifold (A.pure_iff.mpr b) q)
  rw [ideal_class (i := j) g.presentation hg hM htr hno,
    (class_eq_iff _ (Cartier.Twist.rank D⁻¹)).mpr ⟨hi⟩]
  change -pic D⁻¹ = pic D
  rw [pic_inv,neg_neg]

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.point_of_zero
