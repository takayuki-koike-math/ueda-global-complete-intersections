import CLPTDuo
import CLPTSolvable
import CLPTPhaseDb
import CLPTPhasePotential

/-! # The exponential change of frame for the ambient harmonic parameter

The potential need only be given on an open containing the display.
The chart used for either frame need not be a preferred chart of the metric.
-/

open CategoryTheory TopologicalSpace
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault
open Dolbeault.ScalarForms.Smooth.Flatness (sameChart)
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open ANNS.ChapterII ANNS.ChapterII.Ringed
open KT3.IdealSequence KT3.StructureDual
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 175000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section

open KahlerOne LaurentFamily
variable {X Y : TopCat.{0}} [T2Space X] [CompactSpace X]
    {A : Atlas Y} {AX : Atlas X} {i : A.object ⟶ AX.object}
    {J : Type} {W : J → Opens X} {O : Opens X}
    {E L : HolBundle.Object AX 1} {q : ℕ}

theorem phase_smooth {bx : AX.Pure (q+1)}
    (gx : Fundamental.Metric bx) (a : Space gx) (D : Potential W)
    (hd : Potential.Differential gx a D) (j : J) (d : Duo E L O) (h : O ≤ W j) :
    d.Smooth (fun x => Complex.exp (HodgeGauge.factor * (D.p j x : ℂ))) := by
  let f : X → ℂ := fun x => D.p j x
  have hs : (ScalarForms.line AX).SmoothOn (W j) f :=
    HodgeGauge.smooth_local_scalar bx (f := f) (U := W j) (fun x hx =>
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd j x x hx (bx.mem x)).1)
  exact (contDiffOn_const.mul (hs ⟨sameChart d.right,h⟩)).cexp

variable [SecondCountableTopology X] {bx : AX.Pure (q+1+1)}
    (hi : ClosedEmbedding.Presentation i) (by' : A.Pure (q+1))
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)

theorem phase_dbar (a : Space gx) (D : Potential W)
    (hd : Potential.Differential gx a D) (j : J)
    (d : Duo E (idealLine hi bx by') O) (h : O ≤ W j) :
    let g := d.col (phase_smooth gx a D hd j d h)
    let β : WithFrame.Local d.left.domain :=
      ((parameter hi by' gx hx).form ⟨a,Submodule.mem_top⟩).val ⟨d.right,le_top⟩
    onForms d.left.domain .anti (scalar d.left.domain g) = β * scalar d.left.domain g := by
  obtain ⟨p,hp,hp'⟩ := HodgeGauge.real_potential_section gx hx a D hd j
  refine exp_primitive HodgeGauge.factor_ne hp hp' (sameChart d.right) h
    (d.col (phase_smooth gx a D hd j d h)) ?_
  intro z hz
  exact (ofSmooth_eq _ (phase_smooth gx a D hd j d h) hz).eq_of_nhds

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.phase_smooth
#print axioms KT3.CI.CLPT.phase_dbar
