import DPDivideGlue
import DPDivideOverlap

/-! # Division by the reduced exceptional section on the actual point blow-up

Gluing uses every valid local division simultaneously. On any given ambient frame
and exceptional chart the resulting components agree with the prescribed quotient.
-/

open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8400
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
open HolBundle AnalyticGeometry PointBlowup
open KT3.ResidueStalks.VolumeFrame (shrink)
variable {X : TopCat.{0}} {A : Atlas X} {n m : ℕ}

variable [T1Space X] {p : X} (c : Center A p n) (F : HolBundle.Object A 1)
    {U V : Opens X} {j k : Radial.Idx n} {x : c.space}
    (s : Fin m → Frame.sec F.sheaf ⊤)
    {f g : c.space → H m}

namespace Divide

/-- An open set on which a chosen holomorphic quotient represents the divided sections. -/
structure PatchData where
  base : Opens X
  a : Frame F.sheaf base
  j : Radial.Idx n
  f : c.space → H m
  W : Opens c.space
  sub : W ≤ domain c base j
  good : ∀ z ∈ W, c.atlas.Good f z
  equation : ∀ z ∈ W, components s a (c.proj z) = Radial.equation c j z • f z

theorem neighborhood (a : Frame F.sheaf U) (ha : c.proj x ∈ U)
    (hj : x ∈ Radial.U c j) (hf : c.atlas.Good f x)
    (he : ∀ᶠ y in 𝓝 x, components s a (c.proj y) = Radial.equation c j y • f y) :
    ∃ W : Opens c.space, x ∈ W ∧ W ≤ domain c U j ∧
      (∀ z ∈ W, c.atlas.Good f z) ∧
      (∀ z ∈ W, components s a (c.proj z) = Radial.equation c j z • f z) := by
  obtain ⟨S,hS,ho,hx⟩ := mem_nhds_iff.mp
    (((domain c U j).isOpen.eventually_mem (show x ∈ domain c U j from ⟨ha,hj⟩)).and
      (hf.near.and he))
  exact ⟨⟨S,ho⟩,hx,fun _ hz => (hS hz).1,fun _ hz => (hS hz).2.1,
    fun _ hz => (hS hz).2.2⟩

theorem from_charts (h : ∀ z : c.space, ∃ U : Opens X, ∃ a : Frame F.sheaf U, ∃ j : Radial.Idx n,
      c.proj z ∈ U ∧ z ∈ Radial.U c j ∧ ∃ f : c.space → H m, c.atlas.Good f z ∧
      ∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • f y) :
    ∃ t : Fin m → Frame.sec (corrected c F).sheaf ⊤, ∀ P : PatchData c F s,
      ∀ x ∈ P.W, components t (basis c F P.a P.j) x = P.f x := by
  have cov (x : c.space) : ∃ P : PatchData c F s, x ∈ P.W := by
    obtain ⟨U,a,j,ha,hj,f,hf,he⟩ := h x
    obtain ⟨W,hx,hs,hg,hv⟩ := neighborhood c F s a ha hj hf he
    exact ⟨⟨U,a,j,f,W,hs,hg,hv⟩,hx⟩
  refine glue_sub (fun P : PatchData c F s => P.W) (fun P => domain c P.base P.j)
    cov (fun P => P.sub) (fun P => basis c F P.a P.j) (fun P => P.f)
    (fun P => P.good) ?_
  intro P Q x hp hq
  exact compatible c F s P.a Q.a (P.sub hp).1 (Q.sub hq).1 (P.sub hp).2 (Q.sub hq).2
    (P.good x hp) (Q.good x hq) ((P.W.isOpen.eventually_mem hp).mono P.equation)
    ((Q.W.isOpen.eventually_mem hq).mono Q.equation)

end Divide

theorem divide_coefficients (h : ∀ z : c.space, ∃ U : Opens X, ∃ a : Frame F.sheaf U, ∃ j : Radial.Idx n,
      c.proj z ∈ U ∧ z ∈ Radial.U c j ∧ ∃ f : c.space → H m, c.atlas.Good f z ∧
      ∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • f y) :
    ∃ t : Fin m → Frame.sec (corrected c F).sheaf ⊤,
      ∀ (z : c.space) (U : Opens X) (a : Frame F.sheaf U)
        (j : Radial.Idx n) (f : c.space → H m),
        c.proj z ∈ U → z ∈ Radial.U c j → c.atlas.Good f z →
        (∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • f y) →
        components t (Divide.basis c F a j) =ᶠ[𝓝 z] f := by
  obtain ⟨t,ht⟩ := Divide.from_charts c F s h
  refine ⟨t,?_⟩
  intro z U a j f ha hj hf he
  obtain ⟨W,hz,hs,hg,hv⟩ := Divide.neighborhood c F s a ha hj hf he
  exact (W.isOpen.eventually_mem hz).mono (ht ⟨U,a,j,f,W,hs,hg,hv⟩)

theorem divide (h : ∀ z : c.space, ∃ U : Opens X, ∃ a : Frame F.sheaf U, ∃ j : Radial.Idx n,
      c.proj z ∈ U ∧ z ∈ Radial.U c j ∧ ∃ f : c.space → H m, c.atlas.Good f z ∧
      ∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • f y) :
    ∃ t : Fin m → Frame.sec (corrected c F).sheaf ⊤,
      ∀ (z : c.space) (U : Opens X) (a : Frame F.sheaf U)
        (j : Radial.Idx n) (f : c.space → H m),
        c.proj z ∈ U → z ∈ Radial.U c j → c.atlas.Good f z →
        (∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • f y) →
        ∃ W : Opens c.space, ∃ b : Frame (corrected c F).sheaf W,
          z ∈ W ∧ components t b =ᶠ[𝓝 z] f := by
  obtain ⟨t,ht⟩ := divide_coefficients c F s h
  exact ⟨t, fun z U a j f ha hj hf he => ⟨Divide.domain c U j, Divide.basis c F a j,
    ⟨ha,hj⟩,ht z U a j f ha hj hf he⟩⟩

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Divide.neighborhood
#print axioms KT3.CI.DP.Blow.Divide.from_charts
#print axioms KT3.CI.DP.Blow.divide_coefficients
#print axioms KT3.CI.DP.Blow.divide
