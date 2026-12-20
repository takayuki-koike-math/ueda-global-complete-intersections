import FlatGerm
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Lemma 4.3. A holomorphic primitive along a hypersurface

Use coordinates separately in each chart and compare germs through changes
of coordinates. The normal bundle input is the absence of holomorphic
sections of every strictly negative power. Division by one local defining
equation is the other geometric input to the vanishing argument.
-/

namespace KT3.Primitive
open Filter Asymptotics
open scoped Topology

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `Y j` is the portion of the hypersurface in chart j. At each point of
`overlap j k` the function `ratio j k` compares the two defining equations. -/
structure Charts (A E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  Y : A → Set E
  w : A → E → ℂ
  hol : ∀ j p, p ∈ Y j → AnalyticAt ℂ (w j) p
  zero : ∀ j p, p ∈ Y j → w j p = 0
  dense : ∀ j p, p ∈ Y j → (𝓝[{x | w j x ≠ 0}] p).NeBot
  overlap : A → A → Set E
  change : A → A → E → E
  ratio : A → A → E → ℂ
  left : ∀ j k p, p ∈ overlap j k → p ∈ Y j
  right : ∀ j k p, p ∈ overlap j k → change j k p ∈ Y k
  coord : ∀ j k p, p ∈ overlap j k → ContinuousAt (change j k) p
  cont : ∀ j k p, p ∈ overlap j k → ContinuousAt (ratio j k) p
  compare : ∀ j k p, p ∈ overlap j k →
    ∀ᶠ x in 𝓝 p, w k (change j k x) = w j x * ratio j k x

variable (C : Charts A E)

def Hol (f : A → E → ℂ) : Prop := ∀ j p, p ∈ C.Y j → AnalyticAt ℂ (f j) p

def Glues (f : A → E → ℂ) : Prop :=
  ∀ j k p, p ∈ C.overlap j k → ∀ᶠ x in 𝓝 p, f j x = f k (C.change j k x)

def VanishesOnY (f : A → E → ℂ) : Prop := ∀ j p, p ∈ C.Y j → f j p = 0

def Factors (f r : A → E → ℂ) (m : ℕ) : Prop :=
  ∀ j p, p ∈ C.Y j → ∀ᶠ x in 𝓝 p, f j x = C.w j x ^ m * r j x

/-- Local holomorphic division by one defining equation on each chart. -/
def Division : Prop :=
  ∀ j (g : E → ℂ), (∀ p ∈ C.Y j, AnalyticAt ℂ g p) → (∀ p ∈ C.Y j, g p = 0) →
    ∃ h : E → ℂ, (∀ p ∈ C.Y j, AnalyticAt ℂ h p) ∧
      ∀ p ∈ C.Y j, ∀ᶠ x in 𝓝 p, g x = C.w j x * h x

/-- Transition rule for the coefficient of the m-th power of a defining equation. -/
def NormalSection (m : ℕ) (r : A → E → ℂ) : Prop :=
  ∀ j k p, p ∈ C.overlap j k →
    r j p = C.ratio j k p ^ m * r k (C.change j k p)

/-- Section vanishing for negative powers, tested on holomorphic local lifts. -/
def NoSections : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ r, Hol C r → NormalSection C m r → VanishesOnY C r

variable {f r : A → E → ℂ}

/-- Cancel off the divisor first, then pass to the limit at the base point. -/
theorem normal_section {m : ℕ} (hf : Glues C f) (hr : Hol C r)
    (he : Factors C f r m) : NormalSection C m r := by
  intro j k p hp
  have hj := C.left j k p hp
  have hk := C.right j k p hp
  have ht := C.coord j k p hp
  have hL := (hr j p hj).continuousAt.tendsto
  have hR := ((C.cont j k p hp).tendsto.pow m).mul
    ((hr k _ hk).continuousAt.tendsto.comp ht.tendsto)
  let := C.dense j p hj
  refine tendsto_nhds_unique_of_eventuallyEq
    (hL.mono_left (nhdsWithin_le_nhds (s := {x | C.w j x ≠ 0})))
    (hR.mono_left nhdsWithin_le_nhds) ?_
  have h : ∀ᶠ x in 𝓝 p, C.w j x ≠ 0 →
      r j x = C.ratio j k x ^ m * r k (C.change j k x) := by
    filter_upwards [hf j k p hp, he j p hj, ht.tendsto.eventually (he k _ hk),
      C.compare j k p hp] with x hx h1 h2 h3
    intro hx0
    rw [h1, h2, h3, mul_pow, mul_assoc] at hx
    exact mul_left_cancel₀ (pow_ne_zero m hx0) hx
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2
  exact h1 h2

/-- Once the degree is positive, its coefficient is a section and hence
vanishes. Degree zero is precisely the given normalization of the primitive. -/
theorem all_orders (hd : Division C) (hn : NoSections C)
    (ha : Hol C f) (hf : Glues C f) (hz : VanishesOnY C f) (m : ℕ) :
    ∃ r, Hol C r ∧ Factors C f r m := by
  induction m with
  | zero =>
    exact ⟨f, ha, fun _ _ _ => Eventually.of_forall fun x => by rw [pow_zero, one_mul]⟩
  | succ m ih =>
    obtain ⟨r, hr, he⟩ := ih
    have hr0 : VanishesOnY C r := by
      by_cases hm : m = 0
      · intro j p hp
        have h := (he j p hp).self_of_nhds
        rw [hm, pow_zero, one_mul, hz j p hp] at h
        exact h.symm
      · exact hn m (Nat.pos_of_ne_zero hm) r hr (normal_section C hf hr he)
    choose g hg heq using fun j => hd j (r j) (hr j) (hr0 j)
    refine ⟨g, hg, ?_⟩
    intro j p hp
    filter_upwards [he j p hp, heq j p hp] with x hx hy
    rw [hx, hy, pow_succ, mul_assoc]

theorem vanishing (hd : Division C) (hn : NoSections C)
    (ha : Hol C f) (hf : Glues C f) (hz : VanishesOnY C f)
    (j : A) (p : E) (hp : p ∈ C.Y j) : f j =ᶠ[𝓝 p] 0 := by
  apply KT3.flat_germ (ha j p hp)
  intro m _
  obtain ⟨g, hg, he⟩ := all_orders C hd hn ha hf hz (m + 2)
  have hw : C.w j =O[𝓝 p] fun x => ‖x - p‖ := by
    simpa only [C.zero j p hp, sub_zero] using
      (C.hol j p hp).differentiableAt.isBigO_sub.norm_right
  have hb := (hw.pow (m + 2)).mul ((hg j p hp).continuousAt.tendsto.isBigO_one ℝ)
  simp only [mul_one] at hb
  exact hb.congr' (EventuallyEq.symm (he j p hp)) EventuallyEq.rfl

/-- Transfer the local argument to restriction of forms. The inputs are existence
of normalized primitives for forms with zero pullback, and the identity principle
for global forms in local coordinates. -/
theorem restriction_injective {V W : Type*} [AddGroup V] [AddZeroClass W]
    (hd : Division C) (hn : NoSections C) (res : V →+ W)
    (localForm : V → A → E → E →L[ℂ] ℂ)
    (exactness : ∀ v, res v = 0 → ∃ f, Hol C f ∧ Glues C f ∧ VanishesOnY C f ∧
      ∀ j p, p ∈ C.Y j → localForm v j =ᶠ[𝓝 p] fderiv ℂ (f j))
    (identity : ∀ v, (∀ j p, p ∈ C.Y j → localForm v j =ᶠ[𝓝 p] 0) → v = 0) :
    Function.Injective res := by
  apply (injective_iff_map_eq_zero res).mpr
  intro v hv
  obtain ⟨f, ha, hf, hz, he⟩ := exactness v hv
  apply identity v
  intro j p hp
  have h := (vanishing C hd hn ha hf hz j p hp).fderiv (𝕜 := ℂ)
  rw [fderiv_zero] at h
  exact (he j p hp).trans h

end KT3.Primitive

#print axioms KT3.Primitive.normal_section
#print axioms KT3.Primitive.all_orders
#print axioms KT3.Primitive.vanishing
#print axioms KT3.Primitive.restriction_injective