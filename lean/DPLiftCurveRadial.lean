import DPLiftCurveClass
import DPLiftCurveRange

/-! # §2.1. The exceptional line on any lift of the embedded curve

In an arbitrary blow-up chart the derivative of the embedding is the
derivative of the scalar radial variable times the normalized vector.
Injectivity of the embedding differential forces a simple zero. -/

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

open HolBundle AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal Blow

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {r : ℕ}
    [T2Space X] (c : Center AX (i.val.base q) r)


omit [T2Space X] in
theorem radial_derivative (hi : ClosedEmbedding.Presentation i)
    (b : A.Pure 1) {t : Y → ℂ} {u : Y → H (r+1)}
    (ht : A.Good t q) (h0 : t q = 0) (hu : A.Good u q)
    (he : ∀ᶠ y in 𝓝 q, c.e (i.val.base y) = t y • u y) :
    Function.Surjective (fderiv ℂ ((fun y (_ : Fin 1) => t y) ∘ (b.coord q).symm)
      (b.coord q q)) := by
  let a := b.coord q
  let g := fun y : Y => c.e (i.val.base y)
  have hin : Function.Injective (fderiv ℂ (g ∘ a.symm) (a q)) :=
    (immersionAt_iff (Atlas.regular_of_morphism i q)
      (b.admitted q) c.admitted (b.mem q) c.mem).mp (ResidueStalks.immersion hi q)
  have h₁ : AnalyticAt ℂ (t ∘ a.symm) (a q) :=
    (Atlas.good_iff (b.admitted q) (b.mem q)).mp ht
  have h₂ : AnalyticAt ℂ (u ∘ a.symm) (a q) :=
    (Atlas.good_iff (b.admitted q) (b.mem q)).mp hu
  have hf : g ∘ a.symm =ᶠ[𝓝 (a q)] (t ∘ a.symm) • (u ∘ a.symm) :=
    (a.tendsto_symm (b.mem q)).eventually he
  have h₃ := h₁.differentiableAt.hasFDerivAt.smul h₂.differentiableAt.hasFDerivAt
  let v := fun y (_ : Fin 1) => t y
  let D := fderiv ℂ (v ∘ a.symm) (a q)
  have hv : AnalyticAt ℂ (v ∘ a.symm) (a q) :=
    (analyticAt_pi_iff (f := fun _ : Fin 1 => t ∘ a.symm)).mpr (fun _ => h₁)
  have hd (z : H 1) : fderiv ℂ (g ∘ a.symm) (a q) z = D z 0 • u q := by
    rw [hf.fderiv_eq,h₃.fderiv]
    change t (a.symm (a q)) • fderiv ℂ (u ∘ a.symm) (a q) z +
      fderiv ℂ (t ∘ a.symm) (a q) z • u (a.symm (a q)) = _
    rw [a.left_inv (b.mem q),h0,zero_smul,zero_add]
    let P : H 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    have hp : fderiv ℂ (t ∘ a.symm) (a q) = P.comp D :=
      (P.hasFDerivAt.comp (a q) hv.differentiableAt.hasFDerivAt).fderiv
    rw [hp]
    rfl
  apply (show Function.Injective D.toLinearMap ↔ Function.Surjective D.toLinearMap from
    LinearMap.injective_iff_surjective).mp
  intro x y h
  apply hin
  rw [hd,hd,show D x = D y from h]

variable [T2Space Y] [SecondCountableTopology Y]

theorem exceptional_of_lift (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1)
    (j : A.object ⟶ c.atlas.object) (hj : j ≫ c.morphism = i) :
    Intersection.restrictLine j (Line.cl (Radial.divisorLine c)) =
      pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  let F := (show Y → c.space from j.val.base)
  have f : A.Regular c.atlas F := Atlas.regular_of_morphism j
  have he (y : Y) : c.proj (F y) = i.val.base y :=
    congrArg (fun t : A.object ⟶ AX.object => t.val.base y) hj
  obtain ⟨k,hk⟩ := raw_cover c (F q) ((he q).symm ▸ c.mem)
  let e := Radial.pivot k
  have hp : F q ∈ (patch c e).source := hk
  have hz (y : Y) : Radial.taut c (F y) = 0 ↔ y = q := by
    rw [Radial.zero_iff,he]
    exact hi.closed.injective.eq_iff
  let t := exceptionalEq c e ∘ F
  have h0 : t q = 0 := (exceptional_iff c e hp).mpr (he q)
  have hu := ((good_normalized (basis r) e (p := c.direction (F q)) hp.2).comp
    (F := c.direction) (c.direction_regular hp.1)).comp (f q)
  have h := radial_derivative c hi b ((good_exceptional c e hp).comp (f q)) h0 hu (by
    filter_upwards [(f q).1.eventually ((patch c e).open_source.eventually_mem hp)] with y hy
    exact (congrArg c.e (he y).symm).trans (radial c e hy))
  have eq : Atlas.morphism f = j := Functions.morphism_ext rfl
  rw [← eq]
  refine point_of_pull (Z := TopCat.of c.space) b f (Radial.divisorLine c) (Radial.taut c)
    (Radial.presentation c).good hz (some k) hk (k := fun _ => 1) (good_const _) ?_ h
  filter_upwards [(f q).1.eventually ((patch c e).open_source.eventually_mem hp)] with y hy
  rw [one_mul]
  exact (Radial.in_pivot c k hy).symm

theorem restricted_of_lift (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1)
    (F : HolBundle.Object AX 1) (j : A.object ⟶ c.atlas.object) (hj : j ≫ c.morphism = i) :
    Intersection.restrictLine j (Line.cl (Blow.corrected c F)) =
      Intersection.restrictLine i (Line.cl F) -
        pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  rw [Blow.corrected_class,map_sub,exceptional_of_lift c hi b j hj,
    ← Intersection.restrict_comp,hj]

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.radial_derivative
#print axioms KT3.CI.DP.Strict.exceptional_of_lift
#print axioms KT3.CI.DP.Strict.restricted_of_lift
