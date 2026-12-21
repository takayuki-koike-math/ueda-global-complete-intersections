import SlicePullFrame

/-! # Equality of first jets under restriction and projection -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

def headCL (r : ℕ) : H (r+1) →L[ℂ] H 1 :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.proj 0)

theorem head_good (b : B.object ⟶ AX.object) {f : X → H (r+1)}
    (hf : AX.Good f (b.val.base z)) :
    B.Good (fun y => headCL r (f (b.val.base y))) z := by
  have hh := hf.comp (Atlas.regular_of_morphism b z)
  exact (headCL r).analyticAt _ |>.comp hh

theorem diff_along (b : B.object ⟶ AX.object) {f : X → H (r+1)}
    (hf : AX.Good f (b.val.base z)) :
    let c := (AX.chart (b.val.base z)).e
    let d := (B.chart z).e
    let g := c ∘ (show Z → X from b.val.base) ∘ d.symm
    fderiv ℂ ((fun y => headCL r (f (b.val.base y))) ∘ d.symm) (d z) =
      (headCL r).comp ((fderiv ℂ (f ∘ c.symm) (c (b.val.base z))).comp
        (fderiv ℂ g (d z))) := by
  intro c d g
  have hg : AnalyticAt ℂ g (d z) :=
    (Atlas.good_chart (AX.admits_chart _) (AX.mem _)).comp (Atlas.regular_of_morphism b z)
  have eg : g (d z) = c (b.val.base z) := by simp only [g,Function.comp_apply,d.left_inv (B.mem z)]
  have hh : AnalyticAt ℂ (f ∘ c.symm) (g (d z)) := eg.symm ▸ hf
  have he : ((fun y => headCL r (f (b.val.base y))) ∘ d.symm) =ᶠ[𝓝 (d z)]
      headCL r ∘ ((f ∘ c.symm) ∘ g) := by
    have ht := b.val.base.hom.continuous.continuousAt.tendsto.comp (d.tendsto_symm (B.mem z))
    filter_upwards [ht.eventually (c.open_source.eventually_mem (AX.mem _))] with y hy
    exact congrArg (fun x => headCL r (f x)) (c.left_inv hy).symm
  rw [he.fderiv_eq,fderiv_comp _ (headCL r).differentiableAt
    (hh.comp hg).differentiableAt,(headCL r).fderiv,fderiv_comp _ hh.differentiableAt
    hg.differentiableAt,eg]

theorem first_along (b : B.object ⟶ AX.object) {f : X → H (r+1)}
    {e : Frame M W} (hz : b.val.base z ∈ W)
    (h : SameFirst AX f (components s e) (b.val.base z)) :
    SameFirst B (fun y => headCL r (f (b.val.base y)))
      (components (pullFirst b s) (FlatIdeal.along b e)) z := by
  refine ⟨head_good b h.1,(congrArg (headCL r) h.2.1).trans (map_zero _),?_⟩
  let d := (B.chart z).e
  have he : components (pullFirst b s) (FlatIdeal.along b e) ∘ d.symm =ᶠ[𝓝 (d z)]
      (fun y => headCL r (components s e (b.val.base y))) ∘ d.symm := by
    filter_upwards [(d.tendsto_symm (B.mem z)).eventually
      (b.val.base.hom.continuous.continuousAt.eventually (W.isOpen.eventually_mem hz))] with y hy
    exact funext (fun t => first_eval b s e (z := d.symm y) hy t)
  refine (diff_along b h.1).trans (Eq.trans ?_
    ((diff_along b (components_good s e hz)).symm.trans he.fderiv_eq.symm))
  rw [h.2.2]

end
end KT3.CI
#print axioms KT3.CI.head_good
#print axioms KT3.CI.diff_along
#print axioms KT3.CI.first_along
