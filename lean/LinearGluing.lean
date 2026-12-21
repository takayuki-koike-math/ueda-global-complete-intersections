import LinearSimultaneous
import LinearFrameRestriction

/-! # Unitary frames of the original line on a neighborhood -/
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
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

namespace Cover
variable (P : Cover D n U) {u : J → X → H r} {l : J → X → ℂ}

/-- The new frame divides the original coordinate vector by the correcting unit. -/
theorem corrected_components (b : Frame D.M W) (hx : x ∈ W) (h : P.Correct u l j x)
    (hb : ratio (D.frame (P.g j)) b x = l j x) :
    components D.s b x = u j x := by
  have e := components_change D.s (D.frame (P.g j)) b h.mem hx
  rw [hb] at e
  have ev := e.symm.trans h.correction
  funext a
  exact mul_left_cancel₀ h.nz (congrFun ev a)

theorem corrected_unit (a : Frame D.M V) (b : Frame D.M W)
    (ha : x ∈ V) (hb : x ∈ W) (hj : P.Correct u l j x) (hk : P.Correct u l k x)
    (ej : ratio (D.frame (P.g j)) a x = l j x) (ek : ratio (D.frame (P.g k)) b x = l k x)
    (eq : u j x = ratio a b x • u k x)
    (ht : ∃ t : ℂ, ‖t‖ = 1 ∧ u j x = t • u k x) :
    ‖ratio a b x‖ = 1 := by
  by_cases h : u k x = 0
  · obtain ⟨y,rfl⟩ := hk.defines.mp h
    rw [ratio_rescale (D.frame (P.g j)) (D.frame (P.g k)) a b hj.mem hk.mem ha hb
      (ratio (D.frame (P.g j)) (D.frame (P.g k)) (i.val.base y))]
    · exact D.unit _ _ _ hj.mem hk.mem
    · rw [ej,ek,(hj.onBase y rfl).2,(hk.onBase y rfl).2,one_mul,mul_one]
  obtain ⟨t,ht,he⟩ := ht
  obtain ⟨d,hd⟩ := Function.ne_iff.mp h
  change u k x d ≠ 0 at hd
  have et : ratio a b x = t := mul_right_cancel₀ hd (congrFun (eq.symm.trans he) d)
  rwa [et]

/-- A finite, simultaneous linearization inside the prescribed neighborhood T. -/
def Linearized (T : Opens X) (u : J → X → H r) (l : J → X → ℂ) : Prop :=
  P.Exact u ∧ P.UnitGerms u l ∧
  ∃ (W : J → Opens X) (b : ∀ j, Frame D.M (W j)),
    (∀ y, i.val.base y ∈ iSup W) ∧ (∀ j, W j ≤ T) ∧
    (∀ j x, x ∈ W j → P.Correct u l j x ∧
      ratio (D.frame (P.g j)) (b j) x = l j x ∧ components D.s (b j) x = u j x) ∧
    ∀ j k x, x ∈ W j → x ∈ W k →
      ‖ratio (b j) (b k) x‖ = 1 ∧ u j x = ratio (b j) (b k) x • u k x

theorem linearized [T2Space X] [T2Space Y] [CompactSpace Y] [Fintype J]
    (hi : ClosedEmbedding.Presentation i) (cov : iSup U = ⊤) (ht : ∀ y, i.val.base y ∈ T)
    (hu : P.Exact u) (hl : P.UnitGerms u l) : P.Linearized T u l := by
  obtain ⟨W,hw,hsub,hc,he⟩ := P.simultaneous hi cov ht hu hl
  choose b hb using fun j => frame_of_unit (D.frame (P.g j))
    (show W j ≤ D.G (P.g j) from fun _ hx => (hc j _ hx).mem)
    (l := l j) (fun _ hx => (hc j _ hx).good) (fun _ hx => (hc j _ hx).nz)
  have hm (j : J) (x : X) (hx : x ∈ W j) :=
    P.corrected_components (b j) hx (hc j x hx) (hb j x hx)
  refine ⟨hu,hl,W,b,hw,hsub,fun j x hx => ⟨hc j x hx,hb j x hx,hm j x hx⟩,?_⟩
  intro j k x hj hk
  have e := components_change D.s (b j) (b k) hj hk
  rw [hm j x hj,hm k x hk] at e
  exact ⟨P.corrected_unit (b j) (b k) hj hk (hc j x hj) (hc k x hk) (hb j x hj) (hb k x hk)
    e (he j k x hj hk),e⟩

theorem Linearized.flat {P : Cover D n U} (h : P.Linearized T u l) : FlatNear i D.M := by
  obtain ⟨_,_,W,b,hw,_,_,he⟩ := h
  choose g hg using fun p => Opens.mem_iSup.mp (hw p)
  exact ⟨fun p => W (g p),fun p => b (g p),hg,fun p q x hp hq => (he _ _ x hp hq).1⟩

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.corrected_components
#print axioms KT3.CI.Cover.corrected_unit
#print axioms KT3.CI.Cover.linearized
#print axioms KT3.CI.Cover.Linearized.flat
