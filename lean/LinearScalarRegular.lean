import SliceConvergence

/-! # Regularity of the nonlinear part of a holomorphic fiber coordinate -/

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
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}



def nonlinearPart (a : PatchMap (Fin 1) Y) (z : Y × ℂ) : ℂ :=
  a z.1 (fun _ => z.2) 0 - z.2

theorem nonlinear_regular {a : PatchMap (Fin 1) Y} (h : VectorJet.Regular A a p) :
    ∀ᶠ z in 𝓝 (p, (0 : ℂ)), ContinuousAt (nonlinearPart a) z ∧
      AnalyticAt ℂ (fun t => nonlinearPart a (z.1,t)) z.2 := by
  let c := (A.chart p).e
  let b : H (A.chart p).dim × ℂ → ℂ :=
    fun z => localMap A p a (z.1,fun _ => z.2) 0 - z.2
  have ha : AnalyticAt ℂ (localMap A p a) (c p,0) := h
  have hb : AnalyticAt ℂ b (c p,0) := by
    have h₁ : AnalyticAt ℂ (fun z : H (A.chart p).dim × ℂ => fun _ : Fin 1 => z.2)
        (c p,0) := (analyticAt_pi_iff (f := fun _ => Prod.snd)).mpr fun _ => analyticAt_snd
    have h₂ := ha.comp_of_eq (analyticAt_fst.prod h₁) rfl
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt
      _).comp h₂).sub analyticAt_snd
  let f (z : Y × ℂ) := (c z.1,z.2)
  have hf : Tendsto f (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt (A.mem p)).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  have eq (z : Y × ℂ) (hz : z.1 ∈ c.source) : (b ∘ f) z = nonlinearPart a z := by
    exact congrArg (fun y => a y (fun _ => z.2) 0 - z.2) (c.left_inv hz)
  filter_upwards [hf.eventually hb.eventually_analyticAt,continuousAt_fst.eventually
    (c.open_source.eventually_mem (A.mem p))] with z hz hc
  have hfc : ContinuousAt f z :=
    ((c.continuousAt hc).comp continuousAt_fst).prodMk_nhds continuousAt_snd
  refine ⟨(hz.continuousAt.comp hfc).congr ?_,?_⟩
  · exact (continuousAt_fst.eventually (c.open_source.eventually_mem hc)).mono
      (fun w hw => eq w hw)
  · have he : (fun t => nonlinearPart a (z.1,t)) = fun t => b (c z.1,t) :=
      funext fun t => (eq (z.1,t) hc).symm
    rw [he]
    exact hz.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

end
end KT3.CI
#print axioms KT3.CI.nonlinear_regular
