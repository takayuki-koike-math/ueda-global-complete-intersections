import CIAtlasChanges
import CIOverlapDifferential
import CITransverse

/-! # The prescribed first differential is independent of the product chart

The first-order condition can be tested before choosing any product charts.
The defining functions and the section representatives are compared in the
ambient atlas at the zero locus.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI
open CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r : ℕ} {p : Y} {T : Opens X} {w : X → H r}

def SameFirst (AX : Atlas X) (f w : X → H r) (x : X) : Prop :=
  AX.Good f x ∧ f x = 0 ∧
    fderiv ℂ (f ∘ (AX.chart x).e.symm) ((AX.chart x).e x) =
      fderiv ℂ (w ∘ (AX.chart x).e.symm) ((AX.chart x).e x)

variable {m : ℕ} {x : X} {f : X → H r}
    {c : OpenPartialHomeomorph X (H n)} {d : OpenPartialHomeomorph X (H m)}

theorem chart_derivative (hc : AX.Admits ⟨n,c⟩) (hd : AX.Admits ⟨m,d⟩)
    (hx : x ∈ c.source) (hy : x ∈ d.source) (hf : AX.Good f x) :
    fderiv ℂ (f ∘ c.symm) (c x) =
      (fderiv ℂ (f ∘ d.symm) (d x)).comp (fderiv ℂ (d ∘ c.symm) (c x)) := by
  have he : (f ∘ c.symm) =ᶠ[𝓝 (c x)] (f ∘ d.symm) ∘ (d ∘ c.symm) := by
    filter_upwards [(c.tendsto_symm hx).eventually (d.open_source.eventually_mem hy)] with z hz
    simp only [Function.comp_apply,d.left_inv hz]
  have h₁ : AnalyticAt ℂ (d ∘ c.symm) (c x) :=
    (Atlas.good_iff hc hx).mp (Atlas.good_chart hd hy)
  have h₂ : AnalyticAt ℂ (f ∘ d.symm) ((d ∘ c.symm) (c x)) := by
    rw [Function.comp_apply,c.left_inv hx]
    exact (Atlas.good_iff hd hy).mp hf
  rw [he.fderiv_eq,fderiv_comp _ h₂.differentiableAt h₁.differentiableAt,
    Function.comp_apply,c.left_inv hx]

theorem same_first_iff (hc : AX.Admits ⟨n,c⟩) (hx : x ∈ c.source) (hw : AX.Good w x) :
    SameFirst AX f w x ↔ AX.Good f x ∧ f x = 0 ∧
      fderiv ℂ (f ∘ c.symm) (c x) = fderiv ℂ (w ∘ c.symm) (c x) := by
  constructor
  · rintro ⟨hf,hz,he⟩
    refine ⟨hf,hz,?_⟩
    rw [chart_derivative hc (AX.admits_chart x) hx (AX.mem x) hf,
      chart_derivative hc (AX.admits_chart x) hx (AX.mem x) hw,he]
  · rintro ⟨hf,hz,he⟩
    refine ⟨hf,hz,?_⟩
    rw [chart_derivative (AX.admits_chart x) hc (AX.mem x) hx hf,
      chart_derivative (AX.admits_chart x) hc (AX.mem x) hx hw,he]

namespace Cover
variable {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    (P : Cover D n U)

theorem prescribed_derivative (j : J) {p : Y} (hp : p ∈ U j) :
    HasFDerivAt (D.w (P.g j) ∘ (P.chart j).c.symm) (P.chart j).normalMap
      ((P.chart j).c (i.val.base p)) := by
  let c := (P.chart j).c
  have hc : i.val.base p ∈ c.source := ((P.chart j).trace p hp).1
  apply (P.chart j).normalMap.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(c.tendsto_symm hc).eventually (P.normal j p hp),
    c.open_target.eventually_mem (c.map_source hc)] with z hz ht
  change ((P.chart j).split (c (c.symm z))).2 = D.w (P.g j) (c.symm z) at hz
  rw [c.right_inv ht] at hz
  exact hz.symm

theorem normalized_iff (j : J) (u : X → H r) :
    (P.chart j).Normalized u ↔ ∀ p ∈ U j, SameFirst AX u (D.w (P.g j)) (i.val.base p) := by
  have eq (p : Y) (hp : p ∈ U j) := same_first_iff (f := u) (w := D.w (P.g j))
    (P.chart j).ambient ((P.chart j).trace p hp).1
      (components_good D.s (D.frame (P.g j)) (P.sub j p hp))
  constructor
  · intro h p hp
    obtain ⟨hg,hz,he⟩ := h p hp
    exact (eq p hp).mpr ⟨hg,hz,he.fderiv.trans (P.prescribed_derivative j hp).fderiv.symm⟩
  · intro h p hp
    obtain ⟨hg,hz,he⟩ := (eq p hp).mp (h p hp)
    refine ⟨hg,hz,?_⟩
    rw [← (P.prescribed_derivative j hp).fderiv,← he]
    exact ((Atlas.good_iff (P.chart j).ambient ((P.chart j).trace p hp).1).mp
      hg).differentiableAt.hasFDerivAt

end Cover

end KT3.CI
end
#print axioms KT3.CI.chart_derivative
#print axioms KT3.CI.same_first_iff
#print axioms KT3.CI.Cover.prescribed_derivative
#print axioms KT3.CI.Cover.normalized_iff
