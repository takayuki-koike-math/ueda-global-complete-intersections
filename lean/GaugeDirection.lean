import MontelClass
import ANNS.ChapterIII.FiberUnitaryPowers
import QuotientDisc

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
namespace KT3.Laurent.LocalModel
noncomputable section
open ANNS.ChapterIII.FiberExpansion
variable {Y : TopCat.{0}} {E J B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {d : ℕ} {S : Set (ChartPair E J)} {I : Set J} {R ρ₀ : ℝ}
  {X : Countersequence S I ρ₀} (M : LocalModel Y B d X R)
  {φ : ℕ → ℕ} {b : B → ℂ}

def rotated (φ : ℕ → ℕ) (b : B → ℂ) (j : B) (n : ℕ) (x : Fin d → ℂ) (w : ℂ) :=
  (b j)⁻¹ * (poleSum (X (φ n)).a (X (φ n)).m (M.idx j x) w + (X (φ n)).c (M.idx j x))

/-- The convergence in (4.12) on a fixed compact base set away from the divisor. -/
theorem q_limit (hr : 0 < ρ₀) (h : M.Normalized φ b)
    (j : B) {K : Set (Fin d → ℂ)} (hK : IsCompact K) (hi : K ⊆ M.U j)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ w, δ ≤ ‖w‖ → ‖M.rotated φ b j n x w - 1‖ < ε := by
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact (M.ho j)).mp
    (h.2 j).2 K hi hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos he),
    h.1.tendsto_atTop.eventually (exterior_decay hr X hd (half_pos he))] with n hn hp
  intro x hx w hw
  have hx' := hn x hx
  rw [dist_comm,dist_eq_norm] at hx'
  rw [rotated,mul_add,add_sub_assoc]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,norm_inv,(h.2 j).1,inv_one,one_mul]
  exact (add_lt_add (hp _ w hw) hx').trans_eq (add_halves ε)

theorem outer_one {P : Type*} {r : ℝ} (hr : 0 < ρ₀) (h : M.Normalized φ b)
    (j : B) {K : Set (Fin d → ℂ)} (hK : IsCompact K) (hi : K ⊆ M.U j)
    {δ : ℝ} (hd : 0 < δ) (z : P → ℂ → Fin d → ℂ) (w : P → ℂ → ℂ)
    (hc : ∀ p t, ‖t‖ = r → z p t ∈ K ∧ δ ≤ ‖w p t‖) :
    OuterOne atTop r (fun n p t => M.rotated φ b j n (z p t) (w p t)) := by
  intro ε he
  filter_upwards [M.q_limit hr h j hK hi hd he] with n hn
  exact fun p t ht => hn _ (hc p t ht).1 _ (hc p t ht).2

/-- In the power case this is the actual cochain in the fixed frames.
No identification of the pole cap with the highest nonzero pole is needed. -/
theorem power_class {N : Edges M.inner Torus} (hN : Cech.Closed N)
    (hedge : ∀ n, M.edge n = (-(↑(X n).m : ℤ)) • N) (n : ℕ) :
    M.cls n = -((X n).m • Cech.classOf M.total N hN) := by
  unfold cls
  refine (class_congr M.total (hb := closed_power hN _) (hedge n)).trans ?_
  rw [class_power,neg_smul, natCast_zsmul]

variable [Fintype B] [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- eta represents the class of the rotated sequence from some point on.
The real-linear map to H is an explicit geometric input. -/
theorem small_forms (atlas : ComplexGeometry.Atlas Y)
    (hR : 0 < R) (hr : 0 < ρ₀)
    (toForm : Cech.Class Y ℝ →ₗ[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ r, gauge (toForm r) = onClass Y turn r) :
    ∃ φ b η, M.Normalized φ b ∧ Tendsto η atTop (𝓝 (0 : H)) ∧
      ∀ n, gauge (η n) = M.cls (φ n) := by
  obtain ⟨ψ,b,hψ⟩ := M.normalize hR hr
  obtain ⟨r,hrm,hs⟩ := (M.vanishes hR hr hψ).real_lifts (F := H)
    atlas (fun j => (hψ.2 j).1) M.total (fun n => M.closed (ψ n))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hrm
  have hm : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨fun n => ψ (n+N),b,fun n => toForm (r (n+N)),⟨hψ.1.comp hm,?_⟩,
    (hs toForm).comp hm.tendsto_atTop,?_⟩
  · intro j
    refine ⟨(hψ.2 j).1,?_⟩
    intro V hV x hx
    obtain ⟨s,hs',ht⟩ := (hψ.2 j).2 V hV x hx
    exact ⟨s,hs',hm.tendsto_atTop.eventually ht⟩
  · intro n
    rw [hodge]
    exact hN _ (Nat.le_add_left N n)

theorem direction [FiniteDimensional ℂ H] {G : Type} [AddCommGroup G] (atlas : ComplexGeometry.Atlas Y)
    (hR : 0 < R) (hr : 0 < ρ₀)
    (toForm : Cech.Class Y ℝ →ₗ[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ r, gauge (toForm r) = onClass Y turn r)
    (A : Submodule ℂ H) (restrict : G →+ Cech.Class Y Torus)
    (extend : ∀ v ∈ A, ∃ g, restrict g = gauge v)
    {N : Edges M.inner Torus} (hN : Cech.Closed N)
    (hedge : ∀ n, M.edge n = (-(↑(X n).m : ℤ)) • N)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf M.total N hN) :
    ∃ φ b η, M.Normalized φ b ∧ Tendsto η atTop (𝓝 (0 : H)) ∧
      (∀ n, gauge (η n) = M.cls (φ n)) ∧ Nonempty (OrthogonalLimit A η) := by
  obtain ⟨φ,b,η,h,ht,he⟩ := M.small_forms atlas hR hr toForm gauge hodge
  refine ⟨φ,b,η,h,ht,he,orthogonal_limit A ht ?_⟩
  intro n hn
  obtain ⟨g,hg⟩ := extend _ hn
  apply noExt _ (X (φ n)).positive (-g)
  rw [map_neg,hg,he,M.power_class hN hedge,neg_neg]

end
end KT3.Laurent.LocalModel
#print axioms KT3.Laurent.LocalModel.q_limit
#print axioms KT3.Laurent.LocalModel.outer_one
#print axioms KT3.Laurent.LocalModel.power_class
#print axioms KT3.Laurent.LocalModel.small_forms
#print axioms KT3.Laurent.LocalModel.direction
