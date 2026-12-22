import UedaLaurent

/-! # §2.4. The single correction step for a hypersurface

All coefficient functions here are local holomorphic lifts. The result
depends along the hypersurface only on their restrictions. The remainder
is divisible by the first local equation, even when the other local
equation has been used to expand one of the two inverse powers.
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
    {μ : ℕ} {w u a : X → ℂ}

def normalized (μ : ℕ) (z : ℂ) : ℂ := 1 / ((μ:ℂ) * z^μ)

private theorem scaled (t z : ℂ) :
    normalized μ (t*z) = (t^μ)⁻¹ * normalized μ z := by
  simp only [normalized,one_div,mul_pow,mul_inv]
  ring

private theorem unit_factor (hm : 0 < μ) (hu : A.Good u x) (ha : A.Good a x)
    (hz : u x = 0) (he : ∀ᶠ y in 𝓝 x, w y = u y + u y ^ (μ+1) * a y) :
    ∃ b : X → ℂ, A.Good b x ∧ b x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, w y = b y * u y := by
  refine ⟨fun y => 1 + u y ^ μ * a y,(Jet.constant 1).add (Jet.mul (Jet.pow hu μ) ha),
    by simp [hz,zero_pow hm.ne'],?_⟩
  filter_upwards [he] with y hy
  rw [hy,pow_succ]
  ring

/-- In the notation w = u + a u^(μ+1), the constant term gained by
passing from the original normalized inverse power to the new one is a.
The remainder can be measured using either local equation. -/
theorem normalized_correction (hm : 0 < μ) (hu : A.Good u x) (ha : A.Good a x)
    (hz : u x = 0) (he : ∀ᶠ y in 𝓝 x, w y = u y + u y ^ (μ+1) * a y) :
    ∃ g : X → ℂ, A.Good g x ∧ g x = a x ∧
      (∀ᶠ y in 𝓝 x, u y ≠ 0 ∨ w y ≠ 0 →
        normalized μ (u y) - normalized μ (w y) = g y) ∧
      Jet.Order A x u 1 (fun y => g y - a y) ∧
      Jet.Order A x w 1 (fun y => g y - a y) := by
  obtain ⟨q,hq,h0,hp,r,hr,ht⟩ := inverse_power hm hu ha hz he
  obtain ⟨b,hb,hn,hb'⟩ := unit_factor hm hu ha hz he
  have hc : (μ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let g := fun y => -(μ:ℂ)⁻¹ * q y
  have hd : Jet.Order A x u μ (fun y => g y - a y) := by
    refine ⟨_,Jet.mul (Jet.constant (-(μ:ℂ)⁻¹)) hr,?_⟩
    filter_upwards [ht] with y hy
    dsimp only [g]
    rw [hy]
    field_simp
    ring
  have hs := hd.lower hu hm
  refine ⟨g,Jet.mul (Jet.constant (-(μ:ℂ)⁻¹)) hq,?_,?_,hs,hs.transport (Jet.inv hb hn) ?_⟩
  · dsimp only [g]
    rw [h0,← mul_assoc,neg_mul_neg,inv_mul_cancel₀ hc,one_mul]
  · filter_upwards [hp,hb'] with y hy hw
    intro h
    have hn' : u y ≠ 0 := h.elim id fun hh hu' => hh (by rw [hw,hu',mul_zero])
    dsimp only [g]
    rw [← hy hn']
    simp only [normalized,one_div,mul_inv]
    ring
  · filter_upwards [hb',hb.continuousAt.eventually_ne hn] with y hy hy'
    rw [hy,inv_mul_cancel_left₀ hy']

/-- The normalized Laurent expansion as an estimate off the divisor,
using the original variable w to measure the error. -/
theorem correction_asymptotic (hm : 0 < μ) (hu : A.Good u x) (ha : A.Good a x)
    (hz : u x = 0) (he : ∀ᶠ y in 𝓝 x, w y = u y + u y ^ (μ+1) * a y) :
    (fun y => 1 / ((μ:ℂ) * u y ^ μ) - 1 / ((μ:ℂ) * w y ^ μ) - a y)
      =O[𝓝[{y | w y ≠ 0}] x] w := by
  obtain ⟨g,_,_,hg,_,ho⟩ := normalized_correction hm hu ha hz he
  have h := ho.big.mono (nhdsWithin_le_nhds (s := {y | w y ≠ 0}))
  simp only [pow_one] at h
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hn
  exact congrArg (· - a y) (hy (Or.inr hn)).symm

/-- In a lifted expansion a = f + O(w), the unnormalized difference has
constant term -μ f. The possible choice of lift is absorbed by the error. -/
theorem inverse_asymptotic {v f : X → ℂ}
    (hm : 0 < μ) (hw : A.Good w x) (ha : A.Good a x) (hz : w x = 0)
    (he : ∀ᶠ y in 𝓝 x, v y = w y + w y ^ (μ+1) * a y)
    (hf : Jet.Order A x w 1 (fun y => a y - f y)) :
    (fun y => 1 / (v y)^μ - 1 / (w y)^μ - (-(μ:ℂ) * f y))
      =O[𝓝[{y | w y ≠ 0}] x] w := by
  obtain ⟨g,_,_,hg,r,hr,ht⟩ := inverse_power hm hw ha hz he
  have hd : Jet.Order A x w μ (fun y => g y + (μ:ℂ) * a y) := by
    refine ⟨r,hr,?_⟩
    filter_upwards [ht] with y hy
    rw [hy]
    ring
  have ho := (hd.lower hw hm).diff (hf.times (Jet.constant (μ:ℂ)))
  have h := ho.big.mono (nhdsWithin_le_nhds (s := {y | w y ≠ 0}))
  simp only [pow_one] at h
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hn
  rw [hy hn]
  ring

variable {t : ℂ} {wj wk uj uk Fj Fk : X → ℂ}

/-- On a double overlap, t is the constant transition and a is the
holomorphic quotient before restriction to the hypersurface.
The extension of the corrected difference vanishes on the hypersurface
precisely where the scalar correction equation holds. -/
theorem correction_overlap (hm : 0 < μ)
    (hw : A.Good wj x) (ha : A.Good a x) (hz : wj x = 0)
    (he : ∀ᶠ y in 𝓝 x, t * wk y = wj y + wj y ^ (μ+1) * a y)
    (hj : A.Good uj x) (hFj : A.Good Fj x) (hzj : uj x = 0)
    (hej : ∀ᶠ y in 𝓝 x, wj y = uj y + uj y ^ (μ+1) * Fj y)
    (hk : A.Good uk x) (hFk : A.Good Fk x) (hzk : uk x = 0)
    (hek : ∀ᶠ y in 𝓝 x, wk y = uk y + uk y ^ (μ+1) * Fk y)
    (ht : t ≠ 0) :
    ∃ g : X → ℂ, A.Good g x ∧
      (∀ᶠ y in 𝓝 x, wj y ≠ 0 →
        normalized μ (t * uk y) - normalized μ (uj y) = g y) ∧
      g x = (t^μ)⁻¹ * Fk x - Fj x - a x ∧
      (g x = 0 ↔ (t^μ)⁻¹ * Fk x - Fj x = a x) ∧
      Jet.Order A x wj 1 (fun y => g y - ((t^μ)⁻¹ * Fk y - Fj y - a y)) := by
  obtain ⟨q,hq,hq0,hqe,hqo,_⟩ :=
    normalized_correction (w := fun y => t * wk y) hm hw ha hz he
  obtain ⟨j,hj',hj0,hje,_,hjo⟩ := normalized_correction hm hj hFj hzj hej
  obtain ⟨k,hk',hk0,hke,_,hko⟩ := normalized_correction hm hk hFk hzk hek
  obtain ⟨b,hb,hn,hb'⟩ := unit_factor (w := fun y => t * wk y) hm hw ha hz he
  let g := fun y => (t^μ)⁻¹ * k y - j y - q y
  have hg : A.Good g x :=
    Jet.sub (Jet.sub (Jet.mul (Jet.constant (t^μ)⁻¹) hk') hj') hq
  have h0 : g x = (t^μ)⁻¹ * Fk x - Fj x - a x := by simp only [g,hk0,hj0,hq0]
  refine ⟨g,hg,?_,h0,by rw [h0,sub_eq_zero],?_⟩
  · filter_upwards [hqe,hje,hke,hb',hb.continuousAt.eventually_ne hn] with y ye yj yk yb yn
    intro hy
    have hwk : wk y ≠ 0 := by
      intro h
      apply mul_ne_zero yn hy
      exact yb.symm.trans (by rw [h,mul_zero])
    dsimp only [g]
    rw [← ye (Or.inl hy),← yj (Or.inr hy),← yk (Or.inr hwk),scaled,scaled]
    ring
  · have hk₁ := hko.transport (w := wj) (Jet.mul (Jet.constant t⁻¹) hb) (by
      filter_upwards [hb'] with y hy
      rw [mul_assoc,← hy,inv_mul_cancel_left₀ ht])
    apply (((hk₁.times (Jet.constant (t^μ)⁻¹)).diff hjo).diff hqo).congr
    filter_upwards with y
    dsimp only [g]
    ring

end
end KT3.CI.UedaExpansion

#print axioms KT3.CI.UedaExpansion.normalized_correction
#print axioms KT3.CI.UedaExpansion.correction_asymptotic
#print axioms KT3.CI.UedaExpansion.inverse_asymptotic
#print axioms KT3.CI.UedaExpansion.correction_overlap
