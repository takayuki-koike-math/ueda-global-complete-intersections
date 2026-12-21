import SliceLocusFrame

/-! # The holomorphic affine ratio map off the first divisor -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

variable (s : Fin (r+1) → Frame.sec M ⊤)

/-- The affine chart singled out by the first section. -/
def affineDomain : Set X :=
  {x | ∃ (U : Opens X) (a : Frame M U), x ∈ U ∧ components s a x 0 ≠ 0}

theorem open_affineDomain : IsOpen (affineDomain s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,a,hx,hn⟩
  have h := Atlas.good_pi.mp (components_good s a hx) 0
  filter_upwards [U.isOpen.eventually_mem hx,h.continuousAt.eventually_ne hn] with y hy hz
  exact ⟨U,a,hy,hz⟩

/-- Only the values on `affineDomain s` are used. -/
def affineRatio (x : X) : H r :=
  if h : ∃ v, x ∈ locus s v then h.choose else 0

theorem affineRatio_eq (a : Frame M U) (ha : x ∈ U) (hn : components s a x 0 ≠ 0) :
    affineRatio s x = fun j : Fin r => components s a x j.succ / components s a x 0 := by
  have he : ∃ v, x ∈ locus s v := by
    refine ⟨fun j => components s a x j.succ / components s a x 0,
      (mem_locus s _ a ha).mpr fun j => (div_mul_cancel₀ _ hn).symm⟩
  rw [affineRatio,dite_eq_left he]
  funext j
  exact (eq_div_iff hn).mpr (((mem_locus s _ a ha).mp he.choose_spec j).symm)

theorem affineRatio_fiber (hx : x ∈ affineDomain s) (v : H r) :
    affineRatio s x = v ↔ x ∈ locus s v := by
  obtain ⟨_,a,ha,hn⟩ := hx
  rw [affineRatio_eq s a ha hn,mem_locus s v a ha,funext_iff]
  simp only [div_eq_iff hn]

theorem affineRatio_good (hx : x ∈ affineDomain s) : AX.Good (affineRatio s) x := by
  obtain ⟨U,a,ha,hn⟩ := hx
  have h := Atlas.good_pi.mp (components_good s a ha)
  let f := fun y (j : Fin r) => components s a y j.succ / components s a y 0
  have hf : AX.Good f x := by
    apply Atlas.good_pi.mpr
    intro j
    have hn' : components s a ((AX.chart x).e.symm ((AX.chart x).e x)) 0 ≠ 0 := by
      rw [(AX.chart x).e.left_inv (AX.mem x)]
      exact hn
    exact AnalyticAt.div (h j.succ) (h 0) hn'
  apply hf.congr
  filter_upwards [U.isOpen.eventually_mem ha,(h 0).continuousAt.eventually_ne hn] with y hy hz
  exact (affineRatio_eq s a hy hz).symm

theorem affineRatio_derivative (bx : AX.Pure N) (v : H r)
    (a : Frame M U) (ha : x ∈ U) (hn : components s a x 0 ≠ 0) (hl : x ∈ locus s v) :
    fderiv ℂ (constraints s v a ∘ (bx.coord x).symm) (bx.coord x x) =
      components s a x 0 • fderiv ℂ (affineRatio s ∘ (bx.coord x).symm) (bx.coord x x) := by
  have hx : x ∈ affineDomain s := ⟨U,a,ha,hn⟩
  let g := fun y => affineRatio s y - v
  have hg : AX.Good g x := AnalyticAt.sub (affineRatio_good s hx) analyticAt_const
  have hz : g x = 0 := sub_eq_zero.mpr ((affineRatio_fiber s hx v).mpr hl)
  have h := Atlas.good_pi.mp (components_good s a ha) 0
  have he : constraints s v a =ᶠ[𝓝 x] (fun y => components s a y 0) • g := by
    filter_upwards [U.isOpen.eventually_mem ha,h.continuousAt.eventually_ne hn] with y hy hy'
    funext j
    change components s a y j.succ - v j * components s a y 0 =
      components s a y 0 * (affineRatio s y j - v j)
    rw [affineRatio_eq s a hy hy',mul_sub,mul_div_cancel₀ _ hy',mul_comm _ (v j)]
  rw [derivative_scale_zero bx h hg hz he]
  congr 1
  exact fderiv_sub_const _

end KT3.CI
end
#print axioms KT3.CI.open_affineDomain
#print axioms KT3.CI.affineRatio_eq
#print axioms KT3.CI.affineRatio_fiber
#print axioms KT3.CI.affineRatio_good
#print axioms KT3.CI.affineRatio_derivative
