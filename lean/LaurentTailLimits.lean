import LaurentFormLimits

/-! # Using only the charts on a tail of the sequence -/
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

theorem A_eventually {a : ℕ → E → Form E p}
    (hψ : Tendsto ψ atTop atTop) (hK : IsCompact K) (hs : K ⊆ D.V)
    (ho : ∀ j ∈ D.active, D.origin ∈ O j)
    (hN : TendstoUniformlyOn u N₀ atTop K)
    (hp : TendstoUniformlyOn (fun n z => b D.k (ψ n) * e n z) (fun _ => 1) atTop K)
    (he : ∀ᶠ n in atTop, ∃ (T : TubeFrame D.U (α n) (β n)) (N : D.Numerator (β n) p),
      EqOn N.N (u n) K ∧ EqOn T.ε (e n) K ∧
      EqOn (D.patch s b hb (ψ n) T N).A (a n) K) :
    TendstoUniformlyOn a (fun z => (D.w D.k (D.z z))⁻¹ • N₀ z) atTop K := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let ν := fun n => max m n
  have hz : ∀ᶠ n in atTop, ν n = n := (eventually_ge_atTop m).mono fun _ hn => max_eq_right hn
  choose T N h using fun n => hm (ν n) (le_max_left _ _)
  have ht : Tendsto (ψ ∘ ν) atTop atTop := hψ.congr' (hz.mono fun n hn => congrArg ψ hn.symm)
  have hn : TendstoUniformlyOn (fun n => (N n).N) N₀ atTop K := by
    apply hN.congr
    filter_upwards [hz] with n hn
    exact (show EqOn (u n) (u (ν n)) K by rw [hn]; exact fun _ _ => rfl).trans (h n).1.symm
  have hc : TendstoUniformlyOn (fun n z => b D.k (ψ (ν n)) * (T n).ε z)
      (fun _ => 1) atTop K := by
    apply hp.congr
    filter_upwards [hz] with n hn
    intro z hZ
    change b D.k (ψ n) * e n z = b D.k (ψ (ν n)) * (T n).ε z
    rw [(h n).2.1 hZ,hn]
  apply (D.A_limit s b hb T N ht hK hs ho hn hc).congr
  filter_upwards [hz] with n hn
  exact (h n).2.2.trans (show EqOn (a (ν n)) (a n) K by rw [hn]; exact fun _ _ => rfl)

theorem B_eventually {a : ℕ → E → Form E (p+1)}
    (hψ : Tendsto ψ atTop atTop) (hK : IsCompact K) (hs : K ⊆ D.U)
    (ho : ∀ j ∈ D.active, D.origin ∈ O j)
    (hN : TendstoUniformlyOn u N₀ atTop K)
    (hk : D.k ∈ D.active) (hd : ∀ j ∈ D.active, D.DiscCover j K)
    (he : ∀ᶠ n in atTop, ∃ (T : TubeFrame D.U (α n) (β n)) (N : D.Numerator (β n) p),
      EqOn N.N (u n) K ∧
      EqOn (D.patch s b hb (ψ n) T N).B (a n) K) :
    TendstoUniformlyOn a (fun _ => 0) atTop K := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let ν := fun n => max m n
  have hz : ∀ᶠ n in atTop, ν n = n := (eventually_ge_atTop m).mono fun _ hn => max_eq_right hn
  choose T N h using fun n => hm (ν n) (le_max_left _ _)
  have ht : Tendsto (ψ ∘ ν) atTop atTop := hψ.congr' (hz.mono fun n hn => congrArg ψ hn.symm)
  have hn : TendstoUniformlyOn (fun n => (N n).N) N₀ atTop K := by
    apply hN.congr
    filter_upwards [hz] with n hn
    exact (show EqOn (u n) (u (ν n)) K by rw [hn]; exact fun _ _ => rfl).trans (h n).1.symm
  apply (D.B_limit s b hb T N ht hK hs ho hn hk hd).congr
  filter_upwards [hz] with n hn
  exact (h n).2.trans (show EqOn (a (ν n)) (a n) K by rw [hn]; exact fun _ _ => rfl)

end AdaptedLaurent
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.AdaptedLaurent.A_eventually
#print axioms KT3.LaurentFamily.AdaptedLaurent.B_eventually
