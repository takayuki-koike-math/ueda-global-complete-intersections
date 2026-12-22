import K2Inverse
import UedaTypeLinearization.Main.LocalRoots

/-! # Recovering unitary local frames from a positive tensor power -/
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


/-- Apply the singular-curve local root construction in the scalar target. -/
theorem local_power_root {f : X → ℂ} {d : ℕ} (hd : 0 < d) (hx : x ∈ V)
    (hf : ∀ z ∈ V, AX.Good f z) (hn : f x ≠ 0) :
    ∃ (W : Opens X) (l : X → ℂ), x ∈ W ∧ W ≤ V ∧
      ∀ z ∈ W, AX.Good l z ∧ l z ≠ 0 ∧ l z ^ d = f z := by
  obtain ⟨U,l,hu,hx',_,hl,hne,he⟩ := Ueda.Main.exists_local_holomorphic_unit_root
    (E := ℂ) (id : ℂ → ℂ) Set.univ isOpen_univ contMDiffOn_id (f x) (Set.mem_univ _) hn d hd
  have cont : ContinuousOn f (V : Set X) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  let W : Opens X := ⟨(V : Set X) ∩ f ⁻¹' U, cont.isOpen_inter_preimage V.isOpen hu⟩
  refine ⟨W,l ∘ f,⟨hx,hx'⟩,fun _ h => h.1,?_⟩
  intro z hz
  refine ⟨?_,hne _,he _ hz.2⟩
  have ha : AnalyticAt ℂ l (f z) :=
    ((contMDiffOn_iff_contDiffOn.mp hl).differentiableOn (by simp)).analyticAt (hu.mem_nhds hz.2)
  exact ha.comp_of_eq (hf z hz.1) (by simp only [(AX.chart z).e.left_inv (AX.mem z)])

/-- Local units for a positive power suffice to rescale the frames on a
neighborhood. Choices of branches disappear after taking absolute values. -/
theorem flat_of_powers {d : ℕ} (hd : 0 < d)
    (G : Y → Opens X) (a : ∀ p, Frame M (G p)) (b : Y → X → ℂ)
    (hg : ∀ p, i.val.base p ∈ G p)
    (hb : ∀ p x, x ∈ G p → AX.Good (b p) x ∧ b p x ≠ 0)
    (he : ∀ p q x, x ∈ G p → x ∈ G q → ‖ratio (a p) (a q) x ^ d * b q x‖ = ‖b p x‖) :
    FlatNear i M := by
  choose W l hw sub hl using fun p => local_power_root hd (hg p)
    (fun z hz => (hb p z hz).1) (hb p _ (hg p)).2
  choose c hc using fun p => frame_of_unit (a p) (sub p) (l := l p)
    (fun z hz => (hl p z hz).1) (fun z hz => (hl p z hz).2.1)
  refine ⟨W,c,hw,?_⟩
  intro p q z hp hq
  have h := he p q z (sub p hp) (sub q hq)
  rw [← (hl p z hp).2.2,← (hl q z hq).2.2,← mul_pow,norm_pow,norm_pow] at h
  have h' := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hd.ne').mp h
  rw [← hc p z hp,← hc q z hq,ratio_comp (a p) (a q) (c q) (sub p hp) (sub q hq) hq,
    ← ratio_comp (a p) (c p) (c q) (sub p hp) hp hq,norm_mul] at h'
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (ratio_ne (a p) (c p) (sub p hp) hp))
    (h'.trans (mul_one _).symm)

theorem first_of_powers {s : Fin 1 → Frame.sec M ⊤} {d : ℕ} (hd : 0 < d)
    (G : Y → Opens X) (a : ∀ p, Frame M (G p)) (b : Y → X → ℂ)
    (hg : ∀ p, i.val.base p ∈ G p)
    (hb : ∀ p x, x ∈ G p → AX.Good (b p) x ∧ b p x ≠ 0)
    (he : ∀ p q x, x ∈ G p → x ∈ G q → ‖ratio (a p) (a q) x ^ d * b q x‖ = ‖b p x‖) :
    FirstDivisor i s :=
  (flat_of_powers hd G a b hg hb he).first_divisor

end
end KT3.CI
#print axioms KT3.CI.local_power_root
#print axioms KT3.CI.flat_of_powers
#print axioms KT3.CI.first_of_powers
