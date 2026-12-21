import LinearFrameNear

/-! # Effect of the constant frame normalization on the first differential -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {a b c p : Y} {x : X}
    {M : Modules.Mod AX.object.space.toRingedSpace}


namespace Cover
variable (P : Cover D n U) (E : D.Reframe)

include P in
theorem normalized_value (hp : p ∈ U j) (hc : i.val.base p ∈ E.G c) :
    E.atlas.w c (i.val.base p) = 0 := by
  have hw : D.w (P.g j) (i.val.base p) = 0 :=
    ((P.normal j p hp).self_of_nhds).symm.trans (congrArg Prod.snd ((P.chart j).to_zero hp))
  have he := E.change (P.sub j p hp) hc
  rw [hw] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (E.phase_ne (P.sub j p hp) hc)

theorem normalized_phase (hp : p ∈ U j) (hc : i.val.base p ∈ E.G c)
    {u : X → H r} (hu : ∀ᶠ x in 𝓝 (i.val.base p), u x = E.phase (P.g j) c p • E.atlas.w c x) :
    AX.Good u (i.val.base p) ∧ u (i.val.base p) = 0 ∧
      fderiv ℂ (u ∘ (P.chart j).c.symm) ((P.chart j).c (i.val.base p)) =
      fderiv ℂ (D.w (P.g j) ∘ (P.chart j).c.symm) ((P.chart j).c (i.val.base p)) := by
  let C := (P.chart j).c
  let z := i.val.base p
  have hz : z ∈ C.source := ((P.chart j).trace p hp).1
  have h0 : E.atlas.w c z = 0 := P.normalized_value E hp hc
  have hg : AX.Good (E.atlas.w c) z := components_good D.s (E.frame c) hc
  have hg' : AX.Good (fun x => E.phase (P.g j) c p • E.atlas.w c x) z :=
    AnalyticAt.smul (analyticAt_const (v := E.phase (P.g j) c p)) hg
  refine ⟨hg'.congr (EventuallyEq.symm hu),?_,?_⟩
  · exact hu.self_of_nhds.trans ((congrArg (E.phase (P.g j) c p • ·) h0).trans (smul_zero _))
  have hh : AnalyticAt ℂ (E.atlas.w c ∘ C.symm) (C z) :=
    (Atlas.good_iff (P.chart j).ambient hz).mp hg
  have hr : AnalyticAt ℂ (E.cross (P.g j) c ∘ C.symm) (C z) :=
    (Atlas.good_iff (P.chart j).ambient hz).mp (E.cross_good (P.sub j p hp) hc)
  have he : (D.w (P.g j) ∘ C.symm) =ᶠ[𝓝 (C z)]
      ((E.cross (P.g j) c ∘ C.symm) • (E.atlas.w c ∘ C.symm)) := by
    filter_upwards [(C.tendsto_symm hz).eventually
      ((D.G (P.g j) ⊓ E.G c).isOpen.eventually_mem
        (show z ∈ D.G (P.g j) ⊓ E.G c from ⟨P.sub j p hp,hc⟩))] with y hy
    exact E.change hy.1 hy.2
  have hev : u ∘ C.symm =ᶠ[𝓝 (C z)] E.phase (P.g j) c p • (E.atlas.w c ∘ C.symm) :=
    (C.tendsto_symm hz).eventually hu
  have hd := hr.differentiableAt.hasFDerivAt.smul hh.differentiableAt.hasFDerivAt
  have hd' := hh.differentiableAt.hasFDerivAt.const_smul (E.phase (P.g j) c p)
  rw [he.fderiv_eq,hev.fderiv_eq,hd.fderiv,hd'.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  change E.phase (P.g j) c p • fderiv ℂ (E.atlas.w c ∘ C.symm) (C z) w =
    E.cross (P.g j) c (C.symm (C z)) • fderiv ℂ (E.atlas.w c ∘ C.symm) (C z) w +
    fderiv ℂ (E.cross (P.g j) c ∘ C.symm) (C z) w • E.atlas.w c (C.symm (C z))
  rw [C.left_inv hz,h0,smul_zero,add_zero]
  rfl

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.normalized_value
#print axioms KT3.CI.Cover.normalized_phase
