import JetInverseGraph

/-! # A single fiberwise inverse along the zero section

The inverse is selected by the norm of its value, so the local
inverses at different parameter points agree whenever their germs
overlap sufficiently close to the zero section. -/
open Filter
open scoped Topology Classical
namespace KT3.VectorJet
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

variable {F : Type} [NormedAddCommGroup F]

def chooseRoot (e : F → Prop) : F :=
  if h : ∃ z, e z ∧ ∀ w, e w → ‖w‖ ≤ ‖z‖ → z = w then h.choose else 0

theorem chooseRoot_eq {e : F → Prop} {z : F} (hz : e z)
    (hu : ∀ w, e w → ‖w‖ ≤ ‖z‖ → z = w) : z = chooseRoot e := by
  have h : ∃ z, e z ∧ ∀ w, e w → ‖w‖ ≤ ‖z‖ → z = w := ⟨z,hz,hu⟩
  rw [chooseRoot,dite_eq_left h]
  rcases le_total ‖h.choose‖ ‖z‖ with hw|hw
  · exact hu _ h.choose_spec.1 hw
  · exact (h.choose_spec.2 _ hz hw).symm

theorem chooseRoot_near {X : Type} [TopologicalSpace X] {p : X}
    {u : X → F} {e : X → F → Prop} (hu : ContinuousAt u p) (hz : u p = 0)
    (h : ∀ᶠ z in 𝓝 (p,(0 : F)), e z.1 z.2 ↔ u z.1 = z.2) :
    u =ᶠ[𝓝 p] fun x => chooseRoot (e x) := by
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hB
  have hv : Metric.ball (0 : F) r ∈ 𝓝 (u p) := by
    rw [hz]
    exact Metric.ball_mem_nhds _ hr
  filter_upwards [hA,hu hv] with x hx hx'
  have hlocal (w : F) (hw : ‖w‖ ≤ ‖u x‖) : e x w ↔ u x = w := by
    apply hab (a := (x,w))
    exact ⟨hx,hb (mem_ball_zero_iff.mpr (hw.trans_lt (mem_ball_zero_iff.mp hx')))⟩
  exact chooseRoot_eq ((hlocal _ le_rfl).mpr rfl) (fun w he hw => (hlocal w hw).mp he)

def reverseFiber (u : F → F) (w : F) : F := chooseRoot (fun v => u v = w)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {p : E} {u : E × F → F}

theorem inverse_local (ha : AnalyticAt ℂ u (p,0)) (hz : u (p,0) = 0)
    (hd : HasFDerivAt (fun v => u (p,v)) (ContinuousLinearMap.id ℂ F) 0) :
    AnalyticAt ℂ (fun z : E × F => reverseFiber (fun v => u (z.1,v)) z.2) (p,0) ∧
    reverseFiber (fun v => u (p,v)) 0 = 0 ∧
    HasFDerivAt (reverseFiber (fun v => u (p,v))) (ContinuousLinearMap.id ℂ F) 0 ∧
    ∀ᶠ z in 𝓝 (0 : F), u (p,reverseFiber (fun v => u (p,v)) z) = z ∧
      reverseFiber (fun v => u (p,v)) (u (p,z)) = z := by
  let g (z : (E × F) × F) := u (z.1.1,z.2) - z.2
  have hg : AnalyticAt ℂ g ((p,0),0) :=
    (ha.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).sub
      analyticAt_snd
  have hg₀ : g ((p,0),0) = 0 := by simp [g,hz]
  have hg' : HasFDerivAt (fun v => g ((p,0),v)) (0 : F →L[ℂ] F) 0 := by
    have h := hd.sub (hasFDerivAt_id (𝕜 := ℂ) (0 : F))
    rw [sub_self] at h
    exact h
  obtain ⟨w,hw,hw₀,hiff⟩ := JetInverse.implicit_perturbation
    (show AnalyticAt ℂ (@Prod.snd E F) (p,0) from analyticAt_snd) rfl hg hg₀ hg'
  have hgraph : ∀ᶠ z in 𝓝 ((p,(0 : F)),(0 : F)), u (z.1.1,z.2) = z.1.2 ↔ w z.1 = z.2 := by
    filter_upwards [hiff] with z h
    simpa only [g,add_sub_cancel] using h
  let v (z : E × F) := reverseFiber (fun y => u (z.1,y)) z.2
  have hv : w =ᶠ[𝓝 (p,0)] v :=
    chooseRoot_near (e := fun (z : E × F) (y : F) => u (z.1,y) = z.2) hw.continuousAt hw₀ hgraph
  have hv₀ : v (p,0) = 0 := hv.eq_of_nhds.symm.trans hw₀
  have hv' := hw.congr hv
  let r (z : F) := v (p,z)
  have hr : AnalyticAt ℂ r 0 := hv'.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have graph : ∀ᶠ z in 𝓝 ((p,(0 : F)),(0 : F)), u (z.1.1,z.2) = z.1.2 ↔ v z.1 = z.2 := by
    have ht : Tendsto (@Prod.fst (E × F) F) (𝓝 ((p,0),0)) (𝓝 (p,0)) :=
      continuous_fst.continuousAt
    filter_upwards [hgraph,ht.eventually hv] with z h h'
    rw [h,← h']
  have ht₁ : Tendsto (fun z => ((p,z),r z)) (𝓝 (0 : F)) (𝓝 ((p,0),0)) := by
    have ht : Tendsto r (𝓝 0) (𝓝 0) := by
      simpa only [show r 0 = 0 from hv₀] using hr.continuousAt.tendsto
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds ht
  have ht₂ : Tendsto (fun z => ((p,u (p,z)),z)) (𝓝 (0 : F)) (𝓝 ((p,0),0)) := by
    have ht : Tendsto (fun z => u (p,z)) (𝓝 0) (𝓝 0) := by
      simpa only [hz] using hd.continuousAt.tendsto
    exact (tendsto_const_nhds.prodMk_nhds ht).prodMk_nhds tendsto_id
  have he : ∀ᶠ z in 𝓝 (0 : F), u (p,r z) = z ∧ r (u (p,z)) = z := by
    filter_upwards [ht₁.eventually graph,ht₂.eventually graph] with z h₁ h₂
    exact ⟨h₁.mpr rfl,h₂.mp rfl⟩
  refine ⟨hv',hv₀,?_,he⟩
  have hdr : HasFDerivAt (fun z => u (p,z)) (ContinuousLinearMap.id ℂ F) (r 0) := by
    rw [show r 0 = 0 from hv₀]
    exact hd
  have d : HasFDerivAt id (fderiv ℂ r 0) (0 : F) := by
    have hh := hdr.comp 0 hr.differentiableAt.hasFDerivAt
    rw [ContinuousLinearMap.id_comp] at hh
    exact hh.congr_of_eventuallyEq (he.mono fun _ h => h.1.symm)
  have hderiv := d.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : F))
  rw [← hderiv]
  exact hr.differentiableAt.hasFDerivAt

end
end KT3.VectorJet

#print axioms KT3.VectorJet.chooseRoot_eq
#print axioms KT3.VectorJet.chooseRoot_near
#print axioms KT3.VectorJet.inverse_local
