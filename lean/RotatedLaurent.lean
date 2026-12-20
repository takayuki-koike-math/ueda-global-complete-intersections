import OscillationLimit

/-! # Rotated Laurent polynomials on sets separated from the divisor -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



namespace KT3.LaurentFamily
open Leading Laurent Set Metric
noncomputable section
variable {Y : TopCat.{0}} {I Q : Type} {U : I → Opens Y}
  {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A U Q}
  {s : ∀ n, F.Example n} {b : ℕ → ℂ} {i : I}

theorem LocalRate.locally (hb : LocalRate s i b) :
    TendstoLocallyUniformlyOn (fun n x => (b n)⁻¹ * h s n i x)
      (fun _ => 1) atTop (U i : Set Y) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε he x hx
  obtain ⟨W,hw,_,K,_,hk⟩ := hb.2 x hx
  refine ⟨W,mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hw),?_⟩
  have h0 : Tendsto (fun n => K * shrinking 2 n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (shrinking_zero 2).const_mul K
  filter_upwards [h0.eventually (gt_mem_nhds he)] with n hn
  intro y hy
  have hnz := norm_ne_zero_iff.mp ((hb.1 n).trans_ne one_ne_zero)
  have eq : (b n)⁻¹ * h s n i y - 1 = (b n)⁻¹ * (h s n i y - b n) := by
    rw [mul_sub,inv_mul_cancel₀ hnz]
  rw [dist_comm,dist_eq_norm,eq,norm_mul,norm_inv,hb.1,inv_one,one_mul]
  exact (hk n y hy).trans_lt hn

def rotatedQ (s : ∀ n, F.Example n) (b : ℕ → ℂ) (i : I) (n : ℕ) (p : Y) (w : ℂ) :=
  (b n)⁻¹ * value (F.cap (s n).q) (s n).data.f i p w

theorem LocalRate.exterior [LocallyCompactSpace Y] (hb : LocalRate s i b)
    {K : Set Y} (hc : IsCompact K) (hi : K ⊆ ↑(U i))
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ K, ∀ w, δ ≤ ‖w‖ →
      ‖rotatedQ s b i n p w - 1‖ < ε := by
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact (U i).isOpen).mp
    hb.locally K hi hc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos he),
    (shrinking_zero F.ρ₀).eventually (gt_mem_nhds hd),
    (shrinking_zero 1).eventually (gt_mem_nhds (half_pos he))] with n hn hr hs
  intro p hp w hw
  have hc' := hn p hp
  rw [dist_comm,dist_eq_norm] at hc'
  have hpart := KT3.PrincipalPart.exterior (shrinking_mem F.positive n).1
    (m := F.cap (s n).q) (a := fun l => (s n).data.f (l+1) i p)
    (fun z hz => (s n).circles i p (hi hp) z (mem_sphere_zero_iff_norm.mp hz))
    (hr.le.trans hw)
  rw [rotatedQ,value_eq_part_add,mul_add,add_sub_assoc]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,norm_inv,hb.1,inv_one,one_mul]
  exact (add_lt_add (hpart.trans_lt hs) hc').trans_eq (add_halves ε)

theorem LocalRate.transition_error {j : I} {c : ℕ → ℂ} (hi : LocalRate s i b)
    (hj : LocalRate s j c) {x : Y} (hxi : x ∈ U i) (hxj : x ∈ U j) :
    Tendsto (fun n => (b n)⁻¹ * transition (F.edge (s n).q) i j x * c n)
      atTop (𝓝 1) := by
  obtain ⟨W,hw,_,K,_,hk⟩ := hi.2 x hxi
  obtain ⟨Z,hz,_,L,_,hl⟩ := hj.2 x hxj
  have ht : Tendsto (fun n => (L+1+K)*shrinking 2 n) atTop (𝓝 0) := by
    simpa using (shrinking_zero 2).const_mul (L+1+K)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  let t := transition (F.edge (s n).q) i j x
  have hnz := norm_ne_zero_iff.mp ((hi.1 n).trans_ne one_ne_zero)
  have eq : (b n)⁻¹ * t * c n - 1 =
      (b n)⁻¹ * (t * (c n - h s n j x) +
        (t * h s n j x - h s n i x) + (h s n i x - b n)) := by
    rw [show t * (c n - h s n j x) + (t * h s n j x - h s n i x) +
      (h s n i x - b n) = t * c n - b n by ring,mul_sub,inv_mul_cancel₀ hnz,mul_assoc]
  rw [dist_eq_norm,eq,norm_mul,norm_inv,hi.1,inv_one,one_mul]
  apply lt_of_le_of_lt _ hn
  rw [add_mul,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ((s n).defect i j x hxi hxj))) (hk n x hw))
  rw [norm_mul,show ‖t‖ = 1 from unitary _ i j x hxi hxj,one_mul,norm_sub_rev]
  exact hl n x hz

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.LocalRate.locally
#print axioms KT3.LaurentFamily.LocalRate.exterior
#print axioms KT3.LaurentFamily.LocalRate.transition_error
