import CLPTRoot
import LinearDivisor
import PoleTensor
import SliceLocus

/-! # Unitary frames from the numerator of a meromorphic section -/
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


open AnalyticGeometry KT3.IdealSequence KT3.LaurentFamily
variable {I : Modules.Mod AX.object.space.toRingedSpace}
    {U : Opens X} {d : ℕ}

theorem unit_near_pole (hM : SpaceBundle.Flat.definition_2_123 AX.object M 1)
    (hI : Modules.Invertible I) :
    ∃ (G : Y → Opens X) (e : ∀ p, Frame M (G p)) (_a : ∀ p, Frame I (G p)),
      (∀ y, i.val.base y ∈ G y) ∧
      ∀ p q (x : X), x ∈ G p → x ∈ G q → ‖ratio (e p) (e q) x‖ = 1 := by
  obtain ⟨u⟩ := hM
  let b := u.frames.line
  have hb := FlatLine.unitary_of_structure u
  choose j hj using fun p : Y => FlatLine.covers (X := AX.object) b (i.val.base p)
  choose V hv a using fun p : Y => slice_frame hI (i.val.base p)
  let G (p : Y) : Opens X := b.family (j p) ⊓ V p
  choose e he using fun p => frame_of_unit (b.frame (j p)) (W := G p)
    inf_le_left (l := fun _ => 1) (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero)
  choose f _ using fun p => frame_of_unit (Classical.choice (a p)) (W := G p)
    inf_le_right (l := fun _ => 1) (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero)
  refine ⟨G,e,f,fun p => ⟨hj p,hv p⟩,?_⟩
  intro p q z hp hq
  rw [ratio_rescale (b.frame (j p)) (b.frame (j q)) (e p) (e q) hp.1 hq.1 hp hq
    (ratio (b.frame (j p)) (b.frame (j q)) z)]
  · let y : ↥(b.family (j p) ⊓ b.family (j q)) := ⟨z,hp.1,hq.1⟩
    exact (congrArg norm (ratio_val _ _ y)).trans (hb (j p) (j q) y)
  rw [he p z hp,he q z hq,mul_one,one_mul]

theorem pole_ratio (hI : Modules.FiniteLocallyFree I)
    (e : Frame M V) (a : Frame I V) (f : Frame M W) (b : Frame I W)
    (d : ℕ) (hx : x ∈ V) (hy : x ∈ W) :
    ratio (PoleTensor.frame hI e a d) (PoleTensor.frame hI f b d) x =
      ratio e f x * ratio b a x ^ d := by
  let z : ↥(V ⊓ W) := ⟨x,hx,hy⟩
  exact (ratio_val _ _ z).trans (by
    rw [PoleTensor.coeff_frame,map_mul,map_pow]
    exact congrArg₂ (· * ·) (ratio_on e f inf_le_left inf_le_right z).symm
      (congrArg (· ^ d) (ratio_on b a inf_le_right inf_le_left z).symm))

theorem flat_of_inverse_powers (hd : 0 < d)
    (G : Y → Opens X) (a : ∀ p, Frame M (G p)) (b : Y → X → ℂ)
    (hg : ∀ p, i.val.base p ∈ G p)
    (hb : ∀ p x, x ∈ G p → AX.Good (b p) x)
    (hn : ∀ p, b p (i.val.base p) ≠ 0)
    (he : ∀ p q x, x ∈ G p → x ∈ G q → ‖b q x‖ = ‖ratio (a p) (a q) x ^ d‖ * ‖b p x‖) :
    FlatNear i M := by
  have h (p : Y) : ∃ W : Opens X, i.val.base p ∈ W ∧ W ≤ G p ∧ ∀ x ∈ W, b p x ≠ 0 := by
    have h₁ := (hb p _ (hg p)).continuousAt.eventually_ne (hn p)
    obtain ⟨W,hsub,ho,hW⟩ := mem_nhds_iff.mp ((G p).isOpen.eventually_mem (hg p) |>.and h₁)
    exact ⟨⟨W,ho⟩,hW,fun _ hz => (hsub hz).1,fun _ hz => (hsub hz).2⟩
  choose W hw sub hne using h
  choose f hf using fun p => frame_of_unit (a p) (sub p) (l := fun _ => 1)
    (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero)
  refine flat_of_powers hd W f (fun p x => (b p x)⁻¹) hw ?_ ?_
  · intro p z hz
    refine ⟨?_,inv_ne_zero (hne p z hz)⟩
    apply AnalyticAt.inv (hb p z (sub p hz))
    simpa only [Function.comp_apply,(AX.chart z).e.left_inv (AX.mem z)] using hne p z hz
  intro p q z hp hq
  rw [ratio_rescale (a p) (a q) (f p) (f q) (sub p hp) (sub q hq) hp hq
    (ratio (a p) (a q) z)]
  · rw [norm_mul,norm_inv,norm_inv,he p q z (sub p hp) (sub q hq),mul_inv_rev,← mul_assoc,
      mul_comm _ ‖b p z‖⁻¹,mul_assoc,mul_inv_cancel₀
        (norm_ne_zero_iff.mpr (pow_ne_zero _ (ratio_ne _ _ (sub p hp) (sub q hq)))),mul_one]
  rw [hf p z hp,hf q z hq,mul_one,one_mul]

end
end KT3.CI
#print axioms KT3.CI.unit_near_pole
#print axioms KT3.CI.pole_ratio
#print axioms KT3.CI.flat_of_inverse_powers
