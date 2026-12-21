import JetVector

/-! # Order of contact and triangular determination of homogeneous terms -/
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

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {u v w : (ι → ℂ) → ι → ℂ}

omit [Nonempty ι] in
theorem Close.symm (h : Close u v m) : Close v u m :=
  (show (fun z => u z - v z) =O[𝓝 (0 : ι → ℂ)] (fun z => ‖z‖ ^ (m+2)) from h).neg_left.congr'
    (Eventually.of_forall fun _ => neg_sub _ _) EventuallyEq.rfl

omit [Nonempty ι] in
theorem Close.trans (h : Close u v m) (k : Close v w m) : Close u w m := by
  unfold Close at *
  exact (h.add k).congr' (Eventually.of_forall fun z => sub_add_sub_cancel _ _ _) EventuallyEq.rfl

omit [Nonempty ι] in
theorem Close.lower (h : Close u v m) (hle : d ≤ m) : Close u v d := by
  unfold Close at *
  refine h.trans (IsBigO.of_bound 1 ?_)
  have hn : ∀ᶠ z : ι → ℂ in 𝓝 0, ‖z‖ < 1 := continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by simp))
  filter_upwards [hn] with z hz
  rw [norm_pow,norm_pow,Real.norm_of_nonneg (norm_nonneg _),one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt hz) (by omega)

omit [Nonempty ι] in
theorem Close.left (h : Close u v m) (hu : Tendsto u (𝓝 0) (𝓝 0))
    (hv : Tendsto v (𝓝 0) (𝓝 0)) (hw : AnalyticAt ℂ w 0) :
    Close (w ∘ u) (w ∘ v) m := by
  obtain ⟨K,S,hS,hK⟩ := (hw.contDiffAt (n := 1)).exists_lipschitzOnWith
  unfold Close at *
  refine IsBigO.trans (IsBigO.of_bound (K : ℝ) ?_) h
  filter_upwards [hu hS,hv hS] with z hz hz'
  simpa only [dist_eq_norm,Function.comp_apply] using hK.dist_le_mul _ hz _ hz'

omit [Nonempty ι] in
theorem Close.right (h : Close u v m) (hw : AnalyticAt ℂ w 0) (hz : w 0 = 0) :
    Close (u ∘ w) (v ∘ w) m := by
  have ho : w =O[𝓝 0] (fun z => ‖z‖) := by
    simpa only [hz,sub_zero] using hw.differentiableAt.isBigO_sub.norm_right
  unfold Close at *
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hz] using hw.continuousAt.tendsto
  exact (h.comp_tendsto ht).trans (ho.norm_left.pow (m+2))

omit [Nonempty ι] in
theorem Close.inverse {a b : (ι → ℂ) → ι → ℂ}
    (h : Close u v m) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hb0 : b 0 = 0)
    (hu : Tendsto u (𝓝 0) (𝓝 0)) (hv : Tendsto v (𝓝 0) (𝓝 0))
    (ea : ∀ᶠ z in 𝓝 0, a (u z) = z) (eb : ∀ᶠ z in 𝓝 0, v (b z) = z) :
    Close a b m := by
  have ht : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb0] using hb.continuousAt.tendsto
  have k := ((h.symm.left hv hu ha).right hb hb0)
  unfold Close at *
  refine k.congr' ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually ea,eb] with z ez ez'
  simp only [Function.comp_apply,ez',ez]

omit [Nonempty ι] in
theorem part_congr {b c : Blocks ι} (h : ∀ d, d < m → b d = c d) : part b m = part c m := by
  funext z l
  rw [part_apply,part_apply]
  exact congrArg (z l + ·) (Finset.sum_congr rfl fun d hd => by rw [h d (Finset.mem_range.mp hd)])

theorem part_unique {b c : Blocks ι} (h : ∀ r, r ≤ m → Close (part b r) (part c r) r) :
    ∀ d, d < m → b d = c d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have e := part_congr (b := b) (c := c) (m := d) (fun k hk => ih k hk (hk.trans hd))
    have h₁ := h (d+1) hd
    unfold Close at h₁
    apply NormalExpansion.homogeneous_unique
    intro l
    let L := (NormalExpansion.coordinates ι).toContinuousLinearMap
    have hl : (fun z => ‖L z‖) =O[𝓝 (0 : W ι)] (fun z => ‖z‖) := by
      refine IsBigO.of_bound ‖L‖ ?_
      filter_upwards with z
      simpa only [norm_norm] using L.le_opNorm z
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    refine (((isBigO_pi.mp h₁ l).comp_tendsto ht).trans (hl.pow (d+3))).congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    dsimp only [Function.comp_apply]
    rw [part_succ,part_succ,e,add_sub_add_left_eq_sub]
    rfl

end
end KT3.VectorJet
#print axioms KT3.VectorJet.Close.lower
#print axioms KT3.VectorJet.Close.left
#print axioms KT3.VectorJet.Close.right
#print axioms KT3.VectorJet.Close.inverse
#print axioms KT3.VectorJet.part_congr
#print axioms KT3.VectorJet.part_unique
