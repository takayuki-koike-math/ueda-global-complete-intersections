import LaurentTailLimits

/-! # From a single phase at the center to uniform convergence of the primitive -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.LaurentFamily
open Leading Laurent Set ComplexGeometry Step2Flat
noncomputable section

variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))

namespace AdaptedLaurent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : AdaptedLaurent F E)
    {α β : ℕ → E → Form E 1} {p : ℕ}
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {K : Set E} (hK : IsCompact K) {N₀ : E → Form E p}

variable [LocallyCompactSpace Y] {u : ℕ → E → Form E p} {e : ℕ → E → ℂ}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {V : Submodule ℂ H} {η : ℕ → H} (L : OrthogonalLimit V η)
    {x : E} {a : H → E → Form E 1} {d : V → E → Form E 1}
    (R : ParallelFamily D.U x a d) (k : ℕ)

include R in
theorem A_center {m : ℕ → E → Form E p}
    (hx : x ∈ D.U) (hK : IsCompact K) (hs : K ⊆ D.V)
    (ho : ∀ j ∈ D.active, D.origin ∈ O j)
    (hN : TendstoUniformlyOn u N₀ atTop K)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ = 1)
    (hp : Tendsto (fun n => b D.k (L.φ n+k) * c n) atTop (𝓝 1))
    (he : ∀ᶠ n in atTop, ∃ (T : TubeFrame D.U (a (L.b (L.φ n))) (d (L.parameter n)))
      (N : D.Numerator (d (L.parameter n)) p),
      EqOn N.N (u n) K ∧ T.ε x = c n ∧
      EqOn (D.patch s b hb (L.φ n+k) T N).A (m n) K) :
    TendstoUniformlyOn m (fun z => (D.w D.k (D.z z))⁻¹ • N₀ z) atTop K := by
  let ψ := fun n => L.φ n+k
  let e := fun n => (R.frame (L.b (L.φ n)) (L.parameter n) (c n) (hc n)).ε
  have hψ : Tendsto ψ atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_add_right (L.φ n) k) L.strict.tendsto_atTop
  have hunit : ∀ n, ‖b D.k (ψ n) * c n‖ = 1 := by
    intro n
    rw [norm_mul,(hb D.k).1,hc,one_mul]
  have hg : TendstoUniformlyOn (fun n z => b D.k (ψ n) * e n z) (fun _ => 1) atTop K := by
    refine (R.uniform L _ hunit hp hK (hs.trans D.sub)).congr (Eventually.of_forall ?_)
    intro n z _
    simp only [e,ParallelFamily.frame,TubeFrame.rotate_eval,mul_assoc]
  refine D.A_eventually (α := fun n => a (L.b (L.φ n))) (β := fun n => d (L.parameter n))
    s b hb hψ hK hs ho hN hg ?_
  filter_upwards [he] with n hn
  obtain ⟨T,N,hn',ht,hm⟩ := hn
  refine ⟨T,N,hn',?_,hm⟩
  let T₀ := R.frame (L.b (L.φ n)) (L.parameter n) (c n) (hc n)
  have h0 : T.ε x = 1 * T₀.ε x := by
    rw [one_mul,ht]
    exact (R.frame_center _ _ _ _).symm
  intro z hz
  simpa only [one_mul] using T₀.transition T D.ho D.conn hx h0 z (D.sub (hs hz))

end AdaptedLaurent
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.AdaptedLaurent.A_center
