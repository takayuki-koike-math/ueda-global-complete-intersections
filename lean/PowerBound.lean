import Lemma42

/-!
# Specializing the uniform estimate to the inverse powers of the normal bundle

J indexes pairs (chart,base point). Each overlap is expressed in one
ambient coordinate system. The collection of test germs must include
the diagonal germs as well, so regularity is tested throughout the base.
The geometric estimate for the fixed cover is an explicit hypothesis.
-/
namespace KT3.Laurent
open Filter KT3.Gluing
open scoped Topology
noncomputable section

structure ChartPair (E J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  p : E
  left : E → J
  right : E → J
  w : E → ℂ
  wk : E → ℂ
  t : ℂ
  hw : AnalyticAt ℂ w p
  hw0 : w p = 0
  unit : ‖t‖ = 1
  ratio : ∃ L : E → ℂ, AnalyticAt ℂ L p ∧ L p ≠ 0 ∧
    ∀ᶠ x in 𝓝 p, wk x = w x * L x

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A local finite-order solution, including the overlap condition in Lemma 2.4. -/
def ChartPair.Stage (D : ChartPair E J) (f : J → ℕ → ℂ) (m : ℕ) : Prop :=
  ∃ u v e : E → ℂ,
    FiniteInverse D.p (m+1) (fun x => f (D.left x)) D.w u ∧
    FiniteInverse D.p (m+1) (fun x => f (D.right x)) D.wk v ∧
    AnalyticAt ℂ e D.p ∧
    ∀ᶠ x in 𝓝 D.p, D.t * v x - u x = D.w x ^ (m+2) * e x

/-- Evaluation deliberately uses just a finite polynomial in 1/w. -/
def poleSum (a : J → ℕ → ℂ) (m : ℕ) (j : J) (w : ℂ) :=
  ∑ l ∈ Finset.Icc 1 m, a j l * w⁻¹ ^ l

def regularAtIndex (p : E) (idx : E → J) (a : J → ℕ → ℂ) (c : J → ℂ) (m : ℕ) :=
  (∀ l ∈ Finset.Icc 1 m, AnalyticAt ℂ (fun x => a (idx x) l) p) ∧
    AnalyticAt ℂ (fun x => c (idx x)) p

def ChartPair.Compatible (D : ChartPair E J) (a : J → ℕ → ℂ) (c : J → ℂ) (m : ℕ) : Prop :=
  regularAtIndex D.p D.left a c m ∧ regularAtIndex D.p D.right a c m ∧
  ∃ r : E → ℂ, AnalyticAt ℂ r D.p ∧ ∀ᶠ x in 𝓝 D.p, D.w x ≠ 0 →
    D.t⁻¹ ^ m * (poleSum a m (D.right x) (D.wk x) + c (D.right x)) -
      (poleSum a m (D.left x) (D.w x) + c (D.left x)) = D.w x * r x

/-- The restricted input from Proposition 4.1. Only E = N^{-m}, ν = m
and finite Laurent data are needed. The quantifiers over all sections
come after the choice of the two constants. -/
def PowerBound (S : Set (ChartPair E J)) (C ρ : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (a : J → ℕ → ℂ) (c : J → ℂ),
    (∀ D ∈ S, D.Compatible a c m) →
    ∀ M : ℝ, 0 ≤ M → (∀ j w, ‖w‖ = ρ → ‖poleSum a m j w‖ ≤ M) →
    ∀ j, ‖c j‖ ≤ C * M

def poles (f : J → ℕ → ℂ) (m : ℕ) (j : J) (l : ℕ) :=
  principalCoeff (previous (f j) m) m l

def constants (f : J → ℕ → ℂ) (m : ℕ) (j : J) :=
  f j m + known (previous (f j) m) m

variable {m : ℕ} {f : J → ℕ → ℂ} {D : ChartPair E J}

theorem regular_data {p : E} {idx : E → J} {w u : E → ℂ} (hm : 0 < m)
    (h : FiniteInverse p (m+1) (fun x => f (idx x)) w u) :
    regularAtIndex p idx (poles f m) (constants f m) m := by
  have hf : ∀ i ∈ Finset.Ico 1 m, AnalyticAt ℂ (fun x => f (idx x) i) p := by
    intro i hi
    apply h.coeff
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  refine ⟨fun l _ => analytic_principalCoeff (f := fun x => f (idx x)) hf m l, ?_⟩
  have hc := h.coeff m (Finset.mem_Ico.mpr ⟨hm,Nat.lt_succ_self _⟩)
  exact hc.add (analytic_known (f := fun x => f (idx x)) hf m)

theorem ChartPair.Stage.compatible (stage : D.Stage f m) (hm : 0 < m) :
    D.Compatible (poles f m) (constants f m) m := by
  obtain ⟨u,v,e,hj,hk,he,hflat⟩ := stage
  obtain ⟨L,hl,hn,hwk⟩ := D.ratio
  exact ⟨regular_data hm hj, regular_data hm hk,
    overlap hm D.t hj hk D.hw he hflat hl hn hwk⟩

theorem ChartPair.Stage.principal_difference (stage : D.Stage f m) (hm : 0 < m) :
    ∃ g : E → ℂ, AnalyticAt ℂ g D.p ∧
      g D.p = constants f m (D.left D.p) - D.t⁻¹ ^ m * constants f m (D.right D.p) ∧
      ∀ᶠ x in 𝓝 D.p, D.w x ≠ 0 →
        D.t⁻¹ ^ m * poleSum (poles f m) m (D.right x) (D.wk x) -
          poleSum (poles f m) m (D.left x) (D.w x) = g x := by
  obtain ⟨hj,hk,hg⟩ := stage.compatible hm
  exact cech_constant m D.t
    (Pj := fun x => poleSum (poles f m) m (D.left x) (D.w x))
    (Pk := fun x => poleSum (poles f m) m (D.right x) (D.wk x))
    (cj := fun x => constants f m (D.left x)) (ck := fun x => constants f m (D.right x))
    D.hw D.hw0 hj.2 hk.2 hg

theorem PowerBound.apply_stages {S : Set (ChartPair E J)} {C ρ : ℝ} (h : PowerBound S C ρ)
    (stages : ∀ m : ℕ, 0 < m → ∀ D ∈ S, D.Stage f m) : UniformEstimate f C ρ := by
  intro m hm
  exact h m hm (poles f m) (constants f m)
    (fun D hD => (stages m hm D hD).compatible hm)

end
end KT3.Laurent

#print axioms KT3.Laurent.regular_data
#print axioms KT3.Laurent.ChartPair.Stage.compatible
#print axioms KT3.Laurent.ChartPair.Stage.principal_difference
#print axioms KT3.Laurent.PowerBound.apply_stages
