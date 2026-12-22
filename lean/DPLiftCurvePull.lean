import DPLiftCurveNative
import ANNS.ChapterIII.AdjunctionPull
import ANNS.ChapterIII.AdjunctionInclusion

/-! # §2.1. Restriction of a holomorphic section to the curve -/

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
open HolBundle

variable {Y : TopCat.{0}} {A : Atlas Y} {q : Y}

theorem factor_surj (b : A.Pure 1) {t u : Y → H 1} {k : Y → ℂ}
    (hu : A.Good u q) (h0 : u q = 0) (hk : A.Good k q)
    (h : ∀ᶠ y in 𝓝 q, t y = k y • u y)
    (hd : Function.Surjective (fderiv ℂ (t ∘ (b.coord q).symm) (b.coord q q))) :
    Function.Surjective (fderiv ℂ (u ∘ (b.coord q).symm) (b.coord q q)) := by
  let d := b.coord q
  have h₁ : AnalyticAt ℂ (k ∘ d.symm) (d q) :=
    (Atlas.good_iff (b.admitted q) (b.mem q)).mp hk
  have h₂ : AnalyticAt ℂ (u ∘ d.symm) (d q) :=
    (Atlas.good_iff (b.admitted q) (b.mem q)).mp hu
  have he : t ∘ d.symm =ᶠ[𝓝 (d q)] (k ∘ d.symm) • (u ∘ d.symm) :=
    (d.tendsto_symm (b.mem q)).eventually h
  have h₃ := h₁.differentiableAt.hasFDerivAt.smul h₂.differentiableAt.hasFDerivAt
  intro v
  obtain ⟨a,ha⟩ := hd v
  change fderiv ℂ (t ∘ d.symm) (d q) a = v at ha
  rw [he.fderiv_eq,h₃.fderiv] at ha
  change k (d.symm (d q)) • fderiv ℂ (u ∘ d.symm) (d q) a +
    fderiv ℂ (k ∘ d.symm) (d q) a • u (d.symm (d q)) = v at ha
  rw [d.left_inv (b.mem q),h0,smul_zero,add_zero] at ha
  exact ⟨k q • a,(map_smul _ _ _).trans ha⟩

variable [T2Space Y] [SecondCountableTopology Y]
    {Z : TopCat.{0}} {B : Atlas Z} {F : Y → Z}

theorem point_of_pull (b : A.Pure 1) (f : A.Regular B F)
    (L : HolBundle.Object B 1) (s : ∀ z, L.V z) (hs : ∀ z, L.data.Good s z)
    (hz : ∀ y, s (F y) = 0 ↔ y = q)
    (j : L.data.I) (hj : F q ∈ L.data.U j)
    {t : Y → H 1} {k : Y → ℂ} (hk : A.Good k q)
    (h : ∀ᶠ y in 𝓝 q, t y 0 = k y * Adjunction.component L s j (F y))
    (hd : Function.Surjective (fderiv ℂ (t ∘ (b.coord q).symm) (b.coord q q))) :
    Intersection.restrictLine (Atlas.morphism f) (Line.cl L) =
      pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  rw [Adjunction.pull_class]
  let P := L.data.pullObject f
  let u := fun y => s (F y)
  have hu (y : Y) : P.data.Good u y := by
    obtain ⟨i,hi⟩ := L.data.cover (F y)
    apply (Adjunction.pull_good L f (i := i) hi u).mpr
    exact ((L.data.good_iff hi).mp (hs (F y))).comp (f y)
  let D := Adjunction.frameAt L (F q) j
  have hD : q ∈ P.data.U D := ⟨B.mem _,hj⟩
  refine point_of_native b P u hu hz D hD ?_
  refine factor_surj b ((P.data.good_iff hD).mp (hu q)) ?_ hk ?_ hd
  · have h0 : u q = 0 := (hz q).mpr rfl
    rw [h0,map_zero]
  filter_upwards [h,(P.data.U D).isOpen.eventually_mem hD] with y he hy
  have hv : P.data.read D y (u y) = L.data.read j (F y) (s (F y)) :=
    ((L.data.baseCoordinates f).read_eq (i := D) (x := y) hy (u y)).trans
      (L.data.read_localFrame (i := j) hy.2 _)
  rw [hv]
  funext l
  rw [Subsingleton.elim l 0]
  exact he

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.factor_surj
#print axioms KT3.CI.DP.Strict.point_of_pull
