import SliceLocusRatio
import SliceLocusOpen

/-! # Regular directions coincide with regular values of the affine ratio map -/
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

variable {i : A.object ⟶ AX.object} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (n+(r+1))}

/-- The first section cuts out the original base on every directional slice. -/
theorem base_on_locus (h : IsTransverse i bx s)
    (hz : ∀ (x : X) (U : Opens X) (a : Frame M U), x ∈ U → components s a x = 0 →
      ∃ p : Y, i.val.base p = x)
    (v : H r) (a : Frame M U) (ha : x ∈ U) (hl : x ∈ locus s v) :
    components s a x 0 = 0 ↔ ∃ p : Y, i.val.base p = x := by
  constructor
  · intro h₀
    apply hz x U a ha
    funext j
    refine Fin.cases h₀ ?_ j
    intro k
    rw [(mem_locus s v a ha).mp hl k,h₀,mul_zero]
    rfl
  rintro ⟨p,rfl⟩
  rw [(h.at_frame p a ha).1]
  rfl

/-- Away from the base the differential of the slice equations is a
nonzero scalar multiple of the ratio differential. On the base all the
directions are transverse. -/
theorem regular_iff (h : IsTransverse i bx s)
    (hz : ∀ (x : X) (U : Opens X) (a : Frame M U), x ∈ U → components s a x = 0 →
      ∃ p : Y, i.val.base p = x)
    (v : H r) :
    Regular bx s v ↔ ∀ x ∈ affineDomain s, affineRatio s x = v →
      Function.Surjective (fderiv ℂ (affineRatio s ∘ (bx.coord x).symm) (bx.coord x x)) := by
  constructor
  · intro hr x hx he
    have hl := (affineRatio_fiber s hx v).mp he
    obtain ⟨U,a,ha,hn⟩ := hx
    have hd := hr x hl U a ha
    rw [affineRatio_derivative s bx v a ha hn hl] at hd
    have hs := surj_of_scale (inv_ne_zero hn) hd
    rwa [inv_smul_smul₀ hn] at hs
  intro hr x hl U a ha
  by_cases hn : components s a x 0 = 0
  · obtain ⟨p,rfl⟩ := (base_on_locus h hz v a ha hl).mp hn
    exact h.slice_surjective v p a ha
  have hx : x ∈ affineDomain s := ⟨U,a,ha,hn⟩
  rw [affineRatio_derivative s bx v a ha hn hl]
  exact surj_of_scale hn (hr x hx ((affineRatio_fiber s hx v).mpr hl))

end KT3.CI
end
#print axioms KT3.CI.base_on_locus
#print axioms KT3.CI.regular_iff
