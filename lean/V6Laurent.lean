import JetOrder

/-! # §2.4. The inverse powers of a system of type μ

Factoring out the local equation leaves a unit. A polynomial identity
for that unit gives a holomorphic extension and the constant term, with
a remainder divisible by the local equation.
-/

open Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.ComplexGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6300
set_option maxHeartbeats 1200000

namespace KT3.CI.UedaExpansion
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {μ : ℕ} {w v a : X → ℂ}

private def tail : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n+1, r => tail n r + (n+1 : ℂ) * r ^ n

private theorem tail_good (n : ℕ) {r : X → ℂ} (hr : A.Good r x) :
    A.Good (fun y => tail n (r y)) x := by
  induction n with
  | zero => exact Jet.constant 0
  | succ n ih => exact ih.add (Jet.mul (Jet.constant (n+1 : ℂ)) (Jet.pow hr n))

private theorem tail_eq (n : ℕ) (r : ℂ) :
    1 - r ^ n = -(n:ℂ) * (r - 1) * r ^ n + (r - 1)^2 * tail n r := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail,Nat.cast_succ,pow_succ]
    linear_combination ih

private theorem inverse_identity (n : ℕ) (w a r : ℂ) (hw : w ≠ 0)
    (hr : r ≠ 0) (he : r = 1 + w ^ n * a) :
    1 / (w + w ^ (n+1) * a) ^ n - 1 / w ^ n =
    -(n:ℂ) * a + w ^ n * (a ^ 2 * tail n r * (r^n)⁻¹) := by
  have ht := tail_eq n r
  rw [show r - 1 = w ^ n * a by rw [he,add_sub_cancel_left]] at ht
  rw [show w + w ^ (n+1) * a = w * r by rw [he,pow_succ]; ring,mul_pow]
  field_simp
  linear_combination ht

/-- Take v = t_jk w_k and w = w_j. The restriction of the quotient a to
the hypersurface is f_{jk,μ+1}. -/
theorem inverse_power (hm : 0 < μ) (hw : A.Good w x) (ha : A.Good a x)
    (hz : w x = 0) (he : ∀ᶠ y in 𝓝 x, v y = w y + w y ^ (μ+1) * a y) :
    ∃ g : X → ℂ, A.Good g x ∧ g x = -(μ:ℂ) * a x ∧
      (∀ᶠ y in 𝓝 x, w y ≠ 0 → 1 / (v y)^μ - 1 / (w y)^μ = g y) ∧
      ∃ r : X → ℂ, A.Good r x ∧ ∀ᶠ y in 𝓝 x, g y = -(μ:ℂ) * a y + w y^μ * r y := by
  let b := fun y => 1 + w y ^ μ * a y
  have hb : A.Good b x := (Jet.constant 1).add (Jet.mul (Jet.pow hw μ) ha)
  have hn : b x ≠ 0 := by simp [b,hz,zero_pow hm.ne']
  let r := fun y => a y ^ 2 * tail μ (b y) * (b y ^ μ)⁻¹
  have hr : A.Good r x := Jet.mul (Jet.mul (Jet.pow ha 2) (tail_good μ hb))
    (Jet.inv (Jet.pow hb μ) (pow_ne_zero _ hn))
  refine ⟨fun y => -(μ:ℂ) * a y + w y^μ * r y,
    (Jet.mul (Jet.constant (-(μ:ℂ))) ha).add (Jet.mul (Jet.pow hw μ) hr),
    by simp [hz,zero_pow hm.ne'],?_,r,hr,Eventually.of_forall (fun _ => rfl)⟩
  filter_upwards [he,hb.continuousAt.eventually_ne hn] with y hv hy
  intro hy'
  rw [hv]
  exact inverse_identity μ (w y) (a y) (b y) hy' hy rfl

end
end KT3.CI.UedaExpansion

#print axioms KT3.CI.UedaExpansion.inverse_power
