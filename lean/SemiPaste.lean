import SemiCollar
import SemiCutoff

/-! # Pasting the two metric weights in flat frames -/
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

variable (s : Fin r → Frame.sec M ⊤) {L : HolBundle.Object AX 1}
    (e : M ≅ L.sheaf) (h : L.data.Metric)

open RankDescent

theorem local_section_frame (hM : Modules.Invertible M) (z : X) :
    ∃ U : Opens X, z ∈ U ∧ Nonempty (Frame M U) := by
  let F := RankDescent.Frames.ofRank hM
  obtain ⟨j,hj⟩ := F.around z
  exact ⟨F.U j,hj,⟨(F.e j).lineFrame⟩⟩

/-- The value in the background metric does not depend on the frame. -/
theorem global_sum (hM : Modules.Invertible M) :
    ∃ f : X → ℝ, ∀ {U : Opens X} (u : Frame M U) (x : X), x ∈ U →
       f x = length e h u x * mass s u x := by
  choose W hw a using local_section_frame hM
  let u := fun z => Classical.choice (a z)
  exact ⟨fun z => length e h (u z) z * mass s (u z) z,
    fun v z hz => total_change s _ _ e h (hw z) hz⟩

namespace Patches
variable (D : Patches i M) (s : Fin r → Frame.sec M ⊤) {L : HolBundle.Object AX 1}
    (e : M ≅ L.sheaf) (h : L.data.Metric)

def correction (T : Set X) (a : ℝ) (f : X → ℝ) (z : X) : ℝ :=
  if c : z ∈ T ∧ ∃ p, z ∈ D.G p then
    Real.log (length e h (D.u c.2.choose) z) + upperLog kernel a (D.total s z)
  else Real.log (f z)

variable {T : Set X} {a : ℝ} {f : X → ℝ}

theorem inside {p : Y} (hx : x ∈ T) (hp : x ∈ D.G p) :
    D.correction s e h T a f x =
      Real.log (length e h (D.u p) x) + upperLog kernel a (mass s (D.u p) x) := by
  have H : x ∈ T ∧ ∃ q, x ∈ D.G q := ⟨hx,p,hp⟩
  unfold correction
  rw [dite_eq_left H,D.total_eq s hp,length_change (D.u p) _ e h hp H.2.choose_spec,
    D.unit _ _ _ hp H.2.choose_spec,one_pow,one_mul]

theorem outside (hf : ∀ {U : Opens X} (u : Frame M U) (z : X), z ∈ U →
       f z = length e h u z * mass s u z)
    (sub : closure T ⊆ (D.region : Set X)) (pos : 0 < a)
    (low : ∀ y ∈ closure T, y ∉ T → a / 2 < D.total s y)
    (hx : x ∉ T) : D.correction s e h T a f =ᶠ[𝓝 x] Real.log ∘ f := by
  have H : ∀ᶠ z in 𝓝 x, z ∈ T → a / 2 < D.total s z := by
    by_cases hc : x ∈ closure T
    · filter_upwards [(D.total_cont s (sub hc)).eventually (lt_mem_nhds (low x hc hx))] with z h'
      exact fun _ => h'
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hc] with z hz
    exact fun ht => (hz (subset_closure ht)).elim
  filter_upwards [H] with z hz
  by_cases ht : z ∈ T
  · obtain ⟨p,hp⟩ := Opens.mem_iSup.mp (show z ∈ D.region from sub (subset_closure ht))
    have hm := hz ht
    rw [D.total_eq s hp] at hm
    rw [D.inside s e h ht hp,Function.comp_apply,hf (D.u p) z hp,
      Real.log_mul (show 0 < length e h (D.u p) z from size_pos _ h _ hp).ne' ((half_pos pos).trans hm).ne',
      upper_far kernel pos hm.le]
  simp [correction,ht]

end Patches

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.local_section_frame
#print axioms KT3.CI.Semi.global_sum
#print axioms KT3.CI.Semi.Patches.inside
#print axioms KT3.CI.Semi.Patches.outside
