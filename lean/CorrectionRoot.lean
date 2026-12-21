import Solution

/-! # Selecting the normalized inverse independently of the base chart

The local inverse is unique in a product neighborhood of the zero section.
Once the branch is small enough, every root of smaller or equal norm is in
that same neighborhood. This gives a pointwise choice that works on each
germ without choosing a common neighborhood in advance. -/
namespace KT3.Laurent
open Filter
open scoped Topology Classical
noncomputable section

/-- Choose the unique root of least norm when it exists. -/
def selectedRoot (e : ℂ → Prop) : ℂ :=
  if h : ∃ z, e z ∧ ∀ w, e w → ‖w‖ ≤ ‖z‖ → z = w then h.choose else 0

theorem eq_selectedRoot {e : ℂ → Prop} {z : ℂ} (hz : e z)
    (hu : ∀ w, e w → ‖w‖ ≤ ‖z‖ → z = w) : z = selectedRoot e := by
  have h : ∃ z, e z ∧ ∀ w, e w → ‖w‖ ≤ ‖z‖ → z = w := ⟨z,hz,hu⟩
  rw [selectedRoot,dite_eq_left h]
  rcases le_total ‖h.choose‖ ‖z‖ with hw|hw
  · exact hu _ h.choose_spec.1 hw
  · exact (h.choose_spec.2 _ hz hw).symm

theorem eventually_selectedRoot {X : Type*} [TopologicalSpace X] {p : X}
    {u : X → ℂ} {e : X → ℂ → Prop} (hu : ContinuousAt u p) (hz : u p = 0)
    (h : ∀ᶠ z in 𝓝 (p,(0 : ℂ)), e z.1 z.2 ↔ u z.1 = z.2) :
    u =ᶠ[𝓝 p] fun x => selectedRoot (e x) := by
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hB
  have hv : Metric.ball (0 : ℂ) r ∈ 𝓝 (u p) := by
    rw [hz]
    exact Metric.ball_mem_nhds _ hr
  filter_upwards [hA,hu hv] with x hx hx'
  have hlocal (w : ℂ) (hw : ‖w‖ ≤ ‖u x‖) : e x w ↔ u x = w := by
    apply hab (a := (x,w))
    exact ⟨hx,hb (mem_ball_zero_iff.mpr (hw.trans_lt (mem_ball_zero_iff.mp hx')))⟩
  exact eq_selectedRoot ((hlocal _ le_rfl).mpr rfl) (fun w he hw => (hlocal w hw).mp he)

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E} {idx : E → J} {f : J → ℕ → ℂ} {w u : E → ℂ}

theorem Solution.congr {v : E → ℂ} (h : Solution p idx f w u) (he : u =ᶠ[𝓝 p] v) :
    Solution p idx f w v := by
  refine ⟨h.analytic.congr he,he.eq_of_nhds.symm.trans h.zero,
    h.first.congr_of_eventuallyEq he.symm,?_,?_⟩
  · filter_upwards [he,h.equation] with x hx heq
    rw [← hx]
    exact heq
  · filter_upwards [he,h.divisor] with x hx hd
    rw [← hx]
    exact hd

variable [FiniteDimensional ℂ E] {C ρ : ℝ}

theorem UniformEstimate.selected_solution (h : UniformEstimate f C ρ)
    (hC : 0 < C) (hρ : 0 < ρ) (hw : AnalyticAt ℂ w p) (h0 : w p = 0)
    (hr : RegularFamily p idx f) :
    Solution p idx f w (fun x => selectedRoot (fun z =>
      z + (∑' n : ℕ, f (idx x) (n+1) * z^(n+2)) = w x)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨U,ho,hp,hf⟩ := hr
  obtain ⟨V,hs,hv,hpv⟩ := mem_nhds_iff.mp hw.eventually_analyticAt
  have hd : AnalyticOnNhd ℂ w (U ∩ V) := fun _ hx => hs hx.2
  have he := ho.inter hv
  obtain ⟨u,hu,hz,hdu,heq,hdiv,huniq⟩ :=
    h.scalar_inverse hC hρ w p idx (U ∩ V) he ⟨hp,hpv⟩
      (hd.contDiffOn he.uniqueDiffOn) h0
      (fun n => ((hf n).mono Set.inter_subset_left).contDiffOn he.uniqueDiffOn)
  have hsol : Solution p idx f w u := ⟨analytic_of_smooth_germ hu,hz,hdu,heq,hdiv⟩
  exact hsol.congr (eventually_selectedRoot hsol.analytic.continuousAt hz huniq)

end
end KT3.Laurent

#print axioms KT3.Laurent.eq_selectedRoot
#print axioms KT3.Laurent.eventually_selectedRoot
#print axioms KT3.Laurent.Solution.congr
#print axioms KT3.Laurent.UniformEstimate.selected_solution
