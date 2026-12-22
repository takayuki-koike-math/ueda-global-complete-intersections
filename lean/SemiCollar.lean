import SemiFrames

/-! # A uniform regularization level on the boundary of the flat neighborhood -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Semi
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace} {r n : ℕ}
    {U V : Opens X} {x : X}

structure Patches (i : A.object ⟶ AX.object)
    (M : Modules.Mod AX.object.space.toRingedSpace) where
  G : Y → Opens X
  u : ∀ p, Frame M (G p)
  center : ∀ p, i.val.base p ∈ G p
  unit : ∀ p q (x : X), x ∈ G p → x ∈ G q → ‖ratio (u p) (u q) x‖ = 1

namespace Patches
variable (D : Patches i M) (s : Fin r → Frame.sec M ⊤)

def region := iSup D.G

def total (z : X) : ℝ :=
  if h : ∃ p, z ∈ D.G p then mass s (D.u h.choose) z else 0

theorem mem (p : Y) : i.val.base p ∈ D.region := Opens.mem_iSup.mpr ⟨p,D.center p⟩

theorem total_eq {p : Y} (hx : x ∈ D.G p) : D.total s x = mass s (D.u p) x := by
  have h : ∃ q, x ∈ D.G q := ⟨p,hx⟩
  unfold total
  rw [dite_eq_left h,mass_change s _ _ h.choose_spec hx,D.unit _ _ _ h.choose_spec hx,one_pow,one_mul]

theorem total_cont (hx : x ∈ D.region) : ContinuousAt (D.total s) x := by
  obtain ⟨p,hp⟩ := Opens.mem_iSup.mp hx
  apply (mass_smooth s (D.u p) hp).continuousAt.congr
  filter_upwards [(D.G p).isOpen.eventually_mem hp] with z hz
  exact (D.total_eq s hz).symm

/-- On the frontier the sections have no common zero. The same parameter
therefore works for all flat frames, with strict inequality on a collar. -/
theorem collar [T2Space X] [CompactSpace X] (hi : ClosedEmbedding.Presentation i)
    (hz : NoOtherZeros i s) :
    ∃ T : Set X, IsOpen T ∧ (∀ p, i.val.base p ∈ T) ∧ closure T ⊆ (D.region : Set X) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ closure T, x ∉ T → a / 2 < D.total s x := by
  let f : Y → X := i.val.base
  have he : Topology.IsClosedEmbedding f := hi.closed
  obtain ⟨T,hT,ht,hs⟩ := normal_exists_closure_subset he.isClosed_range D.region.isOpen
    (show Set.range f ⊆ (D.region : Set X) by rintro _ ⟨p,rfl⟩; exact D.mem p)
  refine ⟨T,hT,fun p => ht ⟨p,rfl⟩,hs,?_⟩
  let B := closure T \ T
  by_cases h : B.Nonempty
  · have hc : IsCompact B := (isClosed_closure.inter hT.isClosed_compl).isCompact
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn h
      (show ContinuousOn (D.total s) B from fun _ hx => (D.total_cont s (hs hx.1)).continuousWithinAt)
    obtain ⟨p,hp⟩ := Opens.mem_iSup.mp (show x ∈ D.region from hs hx.1)
    have hn : 0 < D.total s x := by
      rw [D.total_eq s hp]
      exact mass_pos s _ hz (fun e => hx.2 (ht e)) hp
    exact ⟨_,hn,fun z h₁ h₂ => (half_lt_self hn).trans_le (hmin (show z ∈ B from ⟨h₁,h₂⟩))⟩
  exact ⟨1,one_pos,fun x h₁ h₂ => (h ⟨x,h₁,h₂⟩).elim⟩

end Patches

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.Patches.mem
#print axioms KT3.CI.Semi.Patches.total_eq
#print axioms KT3.CI.Semi.Patches.total_cont
#print axioms KT3.CI.Semi.Patches.collar
