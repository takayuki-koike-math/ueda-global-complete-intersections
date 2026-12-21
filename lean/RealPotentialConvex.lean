import RealPotential

/-! # A real primitive on a convex complex coordinate domain -/

namespace KT3.LaurentFamily.Potential
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open Step2Flat Set
open scoped ComplexConjugate

open KahlerOne
variable {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] {A : Atlas Y} {q : ℕ}
    {b : A.Pure (q+1)} (g : Fundamental.Metric b) (η : Space g)
    {J : Type} {O : J → Opens Y}

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

private def asLinear : Step2Flat.Form E 1 →L[ℝ] (E →L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem symmetric {α : E → Step2Flat.Form E 1} {x : E}
    (hd : DifferentiableAt ℝ α x) (hc : extDeriv α x = 0) (u v : E) :
    fderiv ℝ (asLinear E ∘ α) x u v = fderiv ℝ (asLinear E ∘ α) x v u := by
  rw [((asLinear E).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  have hh := congrArg (fun t : Step2Flat.Form E 2 => t ![u,v]) hc
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul] at hh
  have h₁ : (0 : Fin 2).removeNth ![u,v] = fun _ => v := by funext j; fin_cases j; rfl
  have h₂ : (1 : Fin 2).removeNth ![u,v] = fun _ => u := by funext j; fin_cases j; rfl
  rw [h₁,h₂,← sub_eq_add_neg] at hh
  exact sub_eq_zero.mp hh

end


theorem turns_im (w : ℂ) :
    HodgeGauge.factor * ((w.im / Real.pi : ℝ) : ℂ) = conj w - w := by
  apply Complex.ext <;> simp [HodgeGauge.factor,Complex.mul_re,Complex.mul_im]
  field_simp [Real.pi_ne_zero]
  ring

variable (hg : g.Kahler)

include hg in
theorem convex_primitive (p : Y) {U : Set (H (q+1))}
    (ho : IsOpen U) (hc : Convex ℝ U) (hU : U ⊆ (b.coord p).target)
    {z : H (q+1)} (hz : z ∈ U) :
    letI := b.charted
    ∃ f : H (q+1) → ℝ, f z = 0 ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ U, dc (fun x => HodgeGauge.factor * (f x : ℂ)) y =
        coordinate (b.coord p) (mixedSpace g η) y := by
  let := b.charted
  let v := holomorphic g η
  let L := asLinear (H (q+1))
  let θ := L ∘ holCoord b v p
  have hd : ContDiffOn ℝ ∞ (holCoord b v p) (b.coord p).target :=
    ScalarSection.smooth b (cycle b v).val p
  have hs : ContDiffOn ℝ ∞ θ U := L.contDiff.comp_contDiffOn (hd.mono hU)
  have hclose : ∀ x ∈ U, ∀ u v, fderiv ℝ θ x u v = fderiv ℝ θ x v u :=
    fun x hx => symmetric _
      ((hd.contDiffAt ((b.coord p).open_target.mem_nhds (hU hx))).differentiableAt (by simp))
      (holCoord_closed v p (hU hx) g hg)
  let F := fun x => ∫ᶜ y in Path.segment z x, θ y
  obtain ⟨hF,h0,hder⟩ := segment_primitive ho hc hs hclose hz
  refine ⟨fun x => (F x).im / Real.pi,by change (F z).im / Real.pi = 0; rw [show F z = 0 from h0]; simp,
    (Complex.imCLM.contDiff.comp_contDiffOn hF).div_const _,?_⟩
  intro y hy
  change dc (fun x => HodgeGauge.factor * (((F x).im / Real.pi : ℝ) : ℂ)) y = _
  rw [show (fun x => HodgeGauge.factor * (((F x).im / Real.pi : ℝ) : ℂ)) = skew F from
    funext fun x => turns_im (F x)]
  ext w
  rw [dc_skew (hder y hy).differentiableAt, (hder y hy).fderiv]
  have hw : θ y (w 0) = holCoord b v p y w :=
    congrArg (holCoord b v p y) (funext fun j => congrArg w (Subsingleton.elim 0 j))
  rw [hw]
  exact (holCoord_value v p (hU hy) w 1).2.symm

end
end KT3.LaurentFamily.Potential
#print axioms KT3.LaurentFamily.Potential.turns_im
#print axioms KT3.LaurentFamily.Potential.convex_primitive
