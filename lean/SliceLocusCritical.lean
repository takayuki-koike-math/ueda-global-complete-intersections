import SliceLocusRegular

/-! # Fibers and critical values on the complement of the base -/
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
    (h : IsTransverse i bx s)
    (hz : ∀ (x : X) (U : Opens X) (a : Frame M U), x ∈ U → components s a x = 0 →
      ∃ p : Y, i.val.base p = x)

include h hz in
theorem locus_off_base (hM : Modules.Invertible M) (v : H r) :
    locus s v \ Set.range i.val.base = {x ∈ affineDomain s | affineRatio s x = v} := by
  ext x
  constructor
  · rintro ⟨hl,hy⟩
    obtain ⟨U,ha,⟨a⟩⟩ := slice_frame hM x
    have hn := mt (base_on_locus h hz v a ha hl).mp hy
    have hx : x ∈ affineDomain s := ⟨U,a,ha,hn⟩
    exact ⟨hx,(affineRatio_fiber s hx v).mpr hl⟩
  rintro ⟨hx,he⟩
  have hl := (affineRatio_fiber s hx v).mp he
  obtain ⟨_,a,ha,hn⟩ := hx
  exact ⟨hl,mt (base_on_locus h hz v a ha hl).mpr hn⟩

include h hz in
theorem critical_values_eq :
    affineRatio s '' {x ∈ affineDomain s | ¬ Function.Surjective
      (fderiv ℂ (affineRatio s ∘ (bx.coord x).symm) (bx.coord x x))} =
      {v | Regular bx s v}ᶜ := by
  ext v
  change _ ↔ ¬ Regular bx s v
  rw [regular_iff h hz v]
  constructor
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩ hv
    exact hn (hv x hx rfl)
  intro hn
  obtain ⟨x,hx⟩ := not_forall.mp hn
  obtain ⟨hd,hx'⟩ := not_imp.mp hx
  obtain ⟨he,hc⟩ := not_imp.mp hx'
  exact ⟨x,⟨hd,hc⟩,he⟩

include h hz in
/-- The ratio map is defined only off the divisor. Its critical values
are nevertheless closed because the total singular incidence is closed
in the product of the compact ambient space and parameter space. -/
theorem closed_critical_values [CompactSpace X] (hM : Modules.Invertible M) :
    IsClosed (affineRatio s '' {x ∈ affineDomain s | ¬ Function.Surjective
      (fderiv ℂ (affineRatio s ∘ (bx.coord x).symm) (bx.coord x x))}) := by
  rw [critical_values_eq h hz]
  exact (open_regular bx s hM).isClosed_compl

end KT3.CI
end
#print axioms KT3.CI.locus_off_base
#print axioms KT3.CI.critical_values_eq
#print axioms KT3.CI.closed_critical_values
