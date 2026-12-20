import ParallelPatchLimits

/-! # Local uniform convergence of the unit parallel frames -/
open Filter Set Topology
open scoped Topology ContDiff
namespace KT3
open Step2Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U K : Set E}

namespace TubeFrame

theorem speed {α β : E → Form E 1} (T : TubeFrame U α β) (ho : IsOpen U)
    {x : E} (hx : x ∈ U) : ‖fderiv ℝ T.ε x‖ = ‖β x - α x‖ := by
  have hd : dc T.ε x = T.ε x • (β x - α x) := by
    rw [smul_sub]
    exact eq_sub_of_add_eq (T.frame ho hx)
  have he : ‖dc T.ε x‖ = ‖fderiv ℝ T.ε x‖ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := ℂ) (0 : Fin 1)).norm_map _
  rw [← he,hd,norm_smul,T.unit_ε,one_mul]

/-- The derivative depends only on the difference of the connections.
The frame may be normalized at a single point of a convex patch. -/
theorem uniform_limit {α β : ℕ → E → Form E 1} (T : ∀ m, TubeFrame U (α m) (β m))
    (ho : IsOpen U) (hs : K ⊆ U) (hc : Convex ℝ K) (hb : Bornology.IsBounded K)
    {x : E} (hx : x ∈ K) (h₀ : Tendsto (fun m => (T m).ε x) atTop (𝓝 1))
    (hd : TendstoUniformlyOn (β - α) 0 atTop K) :
    TendstoUniformlyOn (fun m => (T m).ε) (fun _ => 1) atTop K := by
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hb
  have hp : 0 < C + 1 := add_pos_of_nonneg_of_pos ((dist_nonneg).trans (hC hx hx)) zero_lt_one
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  let δ := ε / 2 / (C + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) hp
  filter_upwards [Metric.tendsto_nhds.mp h₀ _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hd δ hδ] with m hm h
  intro y hy
  have hn (z : E) (hz : z ∈ K) : ‖fderiv ℝ (T m).ε z‖ ≤ δ := by
    rw [(T m).speed ho (hs hz)]
    have hz' := h z hz
    rw [Pi.zero_apply,dist_zero_left] at hz'
    exact hz'.le
  have he := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((T m).smooth_ε.contDiffAt (ho.mem_nhds (hs hz))).differentiableAt
      (by simp)) hn hx hy
  have hxy : ‖y - x‖ < C + 1 := by
    rw [← dist_eq_norm]
    exact (hC hy hx).trans_lt (lt_add_one _)
  have hl : dist ((T m).ε y) ((T m).ε x) < ε/2 := by
    rw [dist_eq_norm]
    exact (he.trans_lt (mul_lt_mul_of_pos_left hxy hδ)).trans_eq (div_mul_cancel₀ _ hp.ne')
  rw [dist_comm]
  exact (dist_triangle _ ((T m).ε x) _).trans_lt ((add_lt_add hl hm).trans_eq (add_halves ε))

end TubeFrame

open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule

namespace LaurentFamily.AdaptedLaurent
open Leading Laurent
variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (D : AdaptedLaurent F E)
    {α β : ℕ → E → Form E 1} (T : ∀ m, TubeFrame D.U (α m) (β m))

/-- The normalization at the reference index suffices for all active
indices. No derivative bounds on the separate gauge constants are needed. -/
theorem frame_limit {j : J} (hj : D.origin ∈ O j)
    (hs : K ⊆ D.U) (hc : Convex ℝ K) (hK : Bornology.IsBounded K)
    {x : E} (hx : x ∈ K) (h₀ : Tendsto (fun m => b D.k m * (T m).ε x) atTop (𝓝 1))
    (hd : TendstoUniformlyOn (β - α) 0 atTop K) :
    TendstoUniformlyOn (fun m => ((D.localGauge s b hb m (T m)).frame j).ε)
      (fun _ => 1) atTop K := by
  let G := fun m => D.localGauge s b hb m (T m)
  apply TubeFrame.uniform_limit _ D.ho hs hc hK hx _ hd
  have ht := D.τ_limit s b hb T hj
  have he (m : ℕ) : ((G m).frame j).ε x = ((G m).τ j)⁻¹ * (b D.k m * (T m).ε x) := by
    have hne : (G m).τ j ≠ 0 :=
      norm_ne_zero_iff.mp (((G m).τ_norm j).trans_ne one_ne_zero)
    have hk : ((G m).frame D.k).ε x = b D.k m * (T m).ε x := by
      rw [(G m).eval,(G m).self,inv_one,mul_one]
      rfl
    rw [← hk,(G m).transition j,inv_mul_cancel_left₀ hne]
  simpa only [inv_one,one_mul] using ((ht.inv₀ one_ne_zero).mul h₀).congr'
    (Eventually.of_forall fun m => (he m).symm)

end LaurentFamily.AdaptedLaurent
end
end KT3

#print axioms KT3.TubeFrame.speed
#print axioms KT3.TubeFrame.uniform_limit
#print axioms KT3.LaurentFamily.AdaptedLaurent.frame_limit
