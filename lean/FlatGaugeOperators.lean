import CLPTAtlas
import CLPTPhase
import LocalCoefficient

/-! # Lemma 2.2. The two differential operators in a smooth unit frame

Write the frame as u times a parallel frame. Its coefficient u is the
exponential of the imaginary local primitive. The exterior derivative
acts on complex-valued real forms. The Dolbeault operator acts on the
local exterior algebra in ANNS, where multiplication is wedge product.
-/

open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open HolBundle HolBundle.Presentation Dolbeault ComplexTangent
open ScalarForms (line)
open ScalarForms.Smooth (coeff)
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Topology ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8100
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

namespace KT3.HodgeGauge
noncomputable section
open KahlerOne LaurentFamily Step2Flat

variable {X : TopCat.{0}} [T2Space X] [CompactSpace X]
    {A : Atlas X} {q : ℕ} {b : A.Pure (q+1)} {J : Type} {W : J → Opens X}
    (g : Fundamental.Metric b) (hg : g.Kahler) (η : Space g) (P : Potential W)

/-- At a point of any preferred chart, the coefficient of the connection
is the real one-form whose value is conjugate eta minus eta
(`KahlerOne.mixed_at`). On every scalar display in the patch the
antiholomorphic term is exactly the scalar (0,1)-form conjugate to eta. -/
def OperatorFormulas : Prop :=
  letI := b.charted
  (∀ j t y, y ∈ W j → y ∈ (b.coord t).source →
    let z := b.coord t y
    let u := fun w => Complex.exp (factor * (P.p j ((b.coord t).symm w) : ℂ))
    ∀ (k : ℕ) (α : H (q+1) → Step2Flat.Form (H (q+1)) k),
      DifferentiableAt ℝ α z →
      extDeriv (fun w => u w • α w) z =
        u z • (extDeriv α z + left (coordinate (b.coord t) (mixedSpace g η) z) (α z))) ∧
  (∀ j (c : (line A).Display), c.base ≤ W j → ∃ u : Scalar c.domain,
    (∀ z ∈ c.domain, u.val z = Complex.exp (factor * (P.p j (c.e.symm z) : ℂ))) ∧
    ∀ α : WithFrame.Local c.domain,
      onForms c.domain .anti (scalar c.domain u * α) =
        scalar c.domain u * (onForms c.domain .anti α +
          coeff c le_top (antiForm b (holomorphic g η)) * α))

private theorem differential_exp {n : ℕ} {f : H n → ℂ} {z : H n}
    (hf : DifferentiableAt ℝ f z) :
    dc (fun w => Complex.exp (f w)) z = Complex.exp (f z) • dc f z := by
  apply ContinuousAlternatingMap.ext
  intro v
  change fderiv ℝ (fun w => Complex.exp (f w)) z (v 0) =
    Complex.exp (f z) • fderiv ℝ f z (v 0)
  rw [hf.hasFDerivAt.cexp.fderiv]
  rfl

include hg in
theorem operator_formulas (hd : Potential.Differential g η P) :
    OperatorFormulas g η P := by
  let := b.charted
  constructor
  · intro j t y hy ht z u k α hα
    let f : H (q+1) → ℂ := fun w => factor * (P.p j ((b.coord t).symm w) : ℂ)
    have hs : ContDiffAt ℝ ∞ f z :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (hd j t y hy ht).1)
    have hf := hs.differentiableAt (by simp)
    have hu : DifferentiableAt ℝ u z := hf.cexp
    have he : dc u z = u z • coordinate (b.coord t) (mixedSpace g η) z := by
      exact (differential_exp hf).trans (congrArg (u z • ·) (hd j t y hy ht).2)
    rw [extDeriv_complex_smul hu hα,he,left_smul_one,smul_add]
    exact add_comm _ _
  · intro j c hc
    obtain ⟨p,hp,hp'⟩ := real_potential_section g hg η P hd j
    let f : X → ℂ := fun x => P.p j x
    have hs : (line A).SmoothOn (W j) f :=
      smooth_local_scalar b (f := f) (U := W j) (fun x hx =>
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd j x x hx (b.mem x)).1)
    let a := fun z => Complex.exp (factor * f (c.e.symm z))
    have ha : ContDiffOn ℝ ∞ a c.domain := (contDiffOn_const.mul (hs ⟨c,hc⟩)).cexp
    let u := ofSmooth a ha
    have hu (z) (hz : z ∈ c.domain) : u.val z = a z := (ofSmooth_eq a ha hz).eq_of_nhds
    refine ⟨u,hu,?_⟩
    intro α
    change (line A).dbar _ 0 0 p = (line A).restrictForm 0 1 le_top
      (factor⁻¹ • (antiCycle g hg (holomorphic g η)).val) at hp'
    rw [antiCycle_val] at hp'
    have hd' := CI.CLPT.exp_primitive factor_ne hp hp' c hc u hu
    rw [partial_wedge .anti (scalar_degree u),Nat.add_zero,pow_zero,one_smul,hd',
      ← scalar_comm,mul_assoc,mul_add,add_comm]

end
end KT3.HodgeGauge

#print axioms KT3.HodgeGauge.operator_formulas
