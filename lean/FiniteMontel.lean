import ANNS.ChapterIII.MontelSequence

/-!
# A common Montel subsequence for a finite family of charts

Apply the one-chart theorem from ANNS on successive subsequences.
The finite set may be empty. No convergence rate is required.
-/

namespace KT3
open Filter ANNS.ChapterIII.Holomorphic
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Polydisc

private theorem along_subsequence {X : Type} [TopologicalSpace X] {f : ℕ → X → ℂ}
    {g : X → ℂ} {s : Set X} (h : TendstoLocallyUniformlyOn f g atTop s)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : TendstoLocallyUniformlyOn (f ∘ ψ) g atTop s := by
  intro v hv x hx
  obtain ⟨t, ht, hl⟩ := h v hv x hx
  exact ⟨t, ht, hψ.tendsto_atTop.eventually hl⟩

/-- A single subsequence works for all the charts and all their partial derivatives.
It suffices to have bounds on each compact set of each chart. -/
theorem finite_montel_compact {n : ℕ} {A : Type} [Fintype A]
    (U : A → Set (H n)) (ho : ∀ j, IsOpen (U j)) (u : A → ℕ → H n → ℂ)
    (hf : ∀ j k, DifferentiableOn ℂ (u j k) (U j))
    (hb : ∀ j S, S ⊆ U j → IsCompact S → ∃ M : ℝ, ∀ k, ∀ x ∈ S, ‖u j k x‖ ≤ M) :
    ∃ (g : A → H n → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j,
      AnalyticOnNhd ℂ (g j) (U j) ∧ TendstoLocallyUniformlyOn (u j ∘ φ) (g j) atTop (U j) ∧
      ∀ a, TendstoLocallyUniformlyOn (fun k => multiD a (u j (φ k))) (multiD a (g j)) atTop
        (U j) := by
  classical
  let P (j : A) (φ : ℕ → ℕ) (g : H n → ℂ) :=
    AnalyticOnNhd ℂ g (U j) ∧ TendstoLocallyUniformlyOn (u j ∘ φ) g atTop (U j) ∧
    ∀ a, TendstoLocallyUniformlyOn (fun k => multiD a (u j (φ k))) (multiD a g) atTop (U j)
  have common (s : Finset A) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j ∈ s, ∃ g, P j φ g := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ hj => False.elim (Finset.notMem_empty _ hj)⟩
    | @insert i s _ ih =>
      obtain ⟨φ, hφ, hprev⟩ := ih
      obtain ⟨g, ψ, hψ, hg, hl, hd⟩ := montel_sequence (u := u i ∘ φ) (ho i)
        (fun k => hf i (φ k)) (by
          intro S hS hc
          obtain ⟨M, hM⟩ := hb i S hS hc
          exact ⟨M, fun k => hM (φ k)⟩)
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨g, hg, hl, hd⟩
      · obtain ⟨f, ha, hlim, hder⟩ := hprev j hj
        exact ⟨f, ha, along_subsequence hlim hψ, fun a => along_subsequence (hder a) hψ⟩
  obtain ⟨φ, hφ, hφ'⟩ := common Finset.univ
  choose g hg using fun j => hφ' j (Finset.mem_univ j)
  exact ⟨g, φ, hφ, hg⟩

/-- §4.2. The uniform bound on the normalized charts supplies every compact bound. -/
theorem finite_montel {n : ℕ} {A : Type} [Fintype A] (U : A → Set (H n))
    (ho : ∀ j, IsOpen (U j)) (u : A → ℕ → H n → ℂ)
    (hf : ∀ j k, DifferentiableOn ℂ (u j k) (U j))
    (hb : ∀ j k x, x ∈ U j → ‖u j k x‖ ≤ 2) :
    ∃ (g : A → H n → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j,
      AnalyticOnNhd ℂ (g j) (U j) ∧ TendstoLocallyUniformlyOn (u j ∘ φ) (g j) atTop (U j) := by
  obtain ⟨g, φ, hφ, hg⟩ := finite_montel_compact U ho u hf
    (fun j _ hS _ => ⟨2, fun k x hx => hb j k x (hS hx)⟩)
  exact ⟨g, φ, hφ, fun j => ⟨(hg j).1, (hg j).2.1⟩⟩

end KT3

#print axioms KT3.finite_montel_compact
#print axioms KT3.finite_montel
