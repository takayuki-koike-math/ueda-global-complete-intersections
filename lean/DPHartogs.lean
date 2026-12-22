import ANNS.ChapterIII.HartogsRemovable
import ANNS.ChapterIII.HolomorphicSectionSpace
import ANNS.ChapterIII.BundleRecovery
import ANNS.ChapterIII.AtlasDimension

/-! # §5. Extension of holomorphic sections through an isolated point

Use the scalar removable-singularity theorem of ANNS III.2.147 in one
bundle frame. The extension changes only the value at the missing point. -/

open TopologicalSpace Filter
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r : ℕ}

/-- A missing scalar value in a chart. Specifying this value gives a
holomorphic germ for any function agreeing off the point. -/
theorem removable_value (b : A.Pure n) (hn : 2 ≤ n) (p : X)
    (f : X → ℂ) (hf : ∀ᶠ x in 𝓝 p, x ≠ p → A.Good f x) :
    ∃ c : ℂ, ∀ g : X → ℂ, g p = c → (∀ x, x ≠ p → g x = f x) → A.Good g p := by
  let a := A.chart p
  have hp : p ∈ a.e.source := A.mem p
  have hm : 2 ≤ a.dim := hn.trans (b p).ge
  have ha : ∀ᶠ z in 𝓝[≠] a.e p, AnalyticAt ℂ (f ∘ a.e.symm) z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [a.e.open_target.mem_nhds (a.e.map_source hp),
      (a.e.tendsto_symm hp).eventually hf] with z hz h
    intro hz'
    have hne : a.e.symm z ≠ p :=
      fun e => hz' ((a.e.right_inv hz).symm.trans (congrArg a.e e))
    have h' := (Atlas.good_iff (A.admits_chart p) (a.e.map_target hz)).mp (h hne)
    change AnalyticAt ℂ (f ∘ a.e.symm) (a.e (a.e.symm z)) at h'
    rwa [a.e.right_inv hz] at h'
  obtain ⟨G,hG,he⟩ := Hartogs.Figure.removable hm ha
  refine ⟨G (a.e p),?_⟩
  intro g hg hg'
  change AnalyticAt ℂ (g ∘ a.e.symm) (a.e p)
  apply hG.congr
  rw [Filter.EventuallyEq,eventually_nhdsWithin_iff] at he
  filter_upwards [a.e.open_target.mem_nhds (a.e.map_source hp),he] with z hz h
  by_cases e : z = a.e p
  · subst z
    rw [Function.comp_apply,a.e.left_inv hp,hg]
  have hne : a.e.symm z ≠ p :=
    fun e' => e ((a.e.right_inv hz).symm.trans (congrArg a.e e'))
  exact (h e).trans (hg' _ hne).symm

theorem extend_point [T2Space X] (b : A.Pure n) (hn : 2 ≤ n)
    (E : HolBundle.Object A r) (p : X) (s : ∀ x, E.V x)
    (hs : ∀ x, x ≠ p → E.data.Good s x) :
    ∃ v : E.data.HolSections ⊤, ∀ x, x ≠ p → v.val ⟨x,trivial⟩ = s x := by
  obtain ⟨i,hp⟩ := E.data.cover p
  let f := fun x => E.data.read i x (s x)
  have h (j : Fin r) : ∀ᶠ x in 𝓝 p, x ≠ p → A.Good (fun x => f x j) x := by
    filter_upwards [(E.data.U i).isOpen.eventually_mem hp] with x hx
    intro hne
    exact Atlas.good_pi.mp ((E.data.good_iff hx).mp (hs x hne)) j
  choose c hc using fun j => removable_value b hn p (fun x => f x j) (h j)
  let u := Function.update s p (E.data.write i p c)
  have hu (x : X) (hne : x ≠ p) : u x = s x := Function.update_of_ne hne _ _
  refine ⟨⟨fun y => u y.val,?_⟩,hu⟩
  apply (E.data.section_criterion _ u (fun _ => rfl)).mpr
  intro x _
  by_cases e : x = p
  · subst x
    apply (E.data.good_iff (i := i) hp).mpr
    apply Atlas.good_pi.mpr
    intro j
    apply hc j
    · rw [show u p = E.data.write i p c from Function.update_self _ _ _,
        E.data.read_write (i := i) hp]
    intro y hy
    rw [hu y hy]
  obtain ⟨k,hk⟩ := E.data.cover x
  apply (E.data.good_iff (i := k) hk).mpr
  apply ((E.data.good_iff (i := k) hk).mp (hs x e)).congr
  filter_upwards [isOpen_ne.mem_nhds e] with y hy
  rw [hu y hy]

end
end KT3.CI.DP
#print axioms KT3.CI.DP.removable_value
#print axioms KT3.CI.DP.extend_point
