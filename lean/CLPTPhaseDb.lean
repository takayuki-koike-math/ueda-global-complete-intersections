import ANNS.ChapterIII.ScalarExponential
import ANNS.ChapterIII.KazamaPluriForms

/-! # Exponentiating a local primitive on an arbitrary smaller chart -/

open TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault
open ScalarForms (line)
open ScalarForms.Smooth (coeff coeff_anti)
open ANNS.ChapterIII.Kazama.Potentials
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Classical ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section

variable {X : Type} [TopologicalSpace X] {AX : Atlas X} {U : Opens X}
    {f : X → ℂ} {p : (line AX).Form U 0 0} {β : (line AX).Form ⊤ 0 1}
    {c : ℂ}

theorem exp_primitive (hc : c ≠ 0) (hp : Represents p f)
    (hd : (line AX).dbar U 0 0 p = (line AX).restrictForm 0 1 le_top (c⁻¹ • β))
    (b : (line AX).Display) (hb : b.base ≤ U)
    (g : Scalar b.domain) (hg : ∀ z ∈ b.domain, g.val z = Complex.exp (c * f (b.e.symm z))) :
    onForms b.domain .anti (scalar b.domain g) =
      coeff b le_top β * scalar b.domain g := by
  let w := readZero p b hb
  have he (z) (hz : z ∈ b.domain) :
      g.val z = Complex.exp ((c • w).val z) := by
    change g.val z = Complex.exp (c * (readZero p b hb).val z)
    rw [hp.read b hb hz,hg z hz]
  have hw : onForms b.domain .anti (scalar b.domain w) = c⁻¹ • coeff b le_top β := by
    unfold w
    rw [read_column,← coeff_anti]
    exact congrArg (coeff b hb) hd
  rw [form_exp he,map_smul,map_smul,hw,smul_inv_smul₀ hc,scalar_comm]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.exp_primitive
