import ANNS.ChapterIII.AtlasLinearMaps
import Mathlib.Analysis.Asymptotics.Defs

/-! # Divisibility of holomorphic germs by a power of a local equation -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1200000

namespace KT3.Jet
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {w f g u v : X → ℂ} {d m : ℕ}

theorem constant (c : ℂ) : A.Good (fun _ => c) x := analyticAt_const

theorem mul (hf : A.Good f x) (hg : A.Good g x) : A.Good (fun z => f z * g z) x :=
  AnalyticAt.mul hf hg

theorem sub (hf : A.Good f x) (hg : A.Good g x) : A.Good (fun z => f z - g z) x :=
  AnalyticAt.sub hf hg

theorem pow (hf : A.Good f x) (m : ℕ) : A.Good (fun z => f z ^ m) x :=
  AnalyticAt.pow hf m

theorem inv (hf : A.Good f x) (hne : f x ≠ 0) : A.Good (fun z => (f z)⁻¹) x := by
  have hn : (f ∘ (A.chart x).e.symm) ((A.chart x).e x) ≠ 0 := by
    rwa [Function.comp_apply,(A.chart x).e.left_inv (A.mem x)]
  exact AnalyticAt.inv hf hn

def Order (A : Atlas X) (x : X) (w : X → ℂ) (d : ℕ) (f : X → ℂ) : Prop :=
  ∃ b : X → ℂ, A.Good b x ∧ ∀ᶠ y in 𝓝 x, f y = w y ^ d * b y

namespace Order

theorem big (h : Order A x w d f) :
    f =O[𝓝 x] (fun y => w y ^ d) := by
  obtain ⟨b,hb,he⟩ := h
  exact ((isBigO_refl (fun y => w y ^ d) (𝓝 x)).mul
    (hb.continuousAt.tendsto.isBigO_one ℂ)).congr' (he.mono fun _ e => e.symm)
      (Eventually.of_forall fun _ => mul_one _)

theorem congr (h : Order A x w d f) (he : f =ᶠ[𝓝 x] g) : Order A x w d g := by
  obtain ⟨b,hb,hh⟩ := h
  exact ⟨b,hb,he.symm.trans hh⟩

theorem of_zero (h : ∀ᶠ y in 𝓝 x, f y = 0) : Order A x w d f :=
  ⟨_,constant 0,h.mono fun _ he => he.trans (mul_zero _).symm⟩

theorem lower (h : Order A x w d f) (hw : A.Good w x) (le : m ≤ d) :
    Order A x w m f := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨_,mul (pow hw (d-m)) hb,?_⟩
  filter_upwards [he] with y hy
  rw [hy,← mul_assoc,← pow_add,Nat.add_sub_of_le le]

theorem times (h : Order A x w d f) (hg : A.Good g x) :
    Order A x w d (fun y => g y * f y) := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨_,mul hg hb,he.mono fun y hy => by dsimp only; rw [hy,mul_left_comm]⟩

theorem cancel (h : Order A x w d (fun y => g y * f y)) (hg : A.Good g x)
    (hn : g x ≠ 0) : Order A x w d f := by
  apply (h.times (inv hg hn)).congr
  filter_upwards [hg.continuousAt.eventually_ne hn] with y hy
  exact inv_mul_cancel_left₀ hy _

theorem diff (h : Order A x w d f) (k : Order A x w d g) :
    Order A x w d (fun y => f y - g y) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := k
  refine ⟨_,sub ha hb,?_⟩
  filter_upwards [he,hf] with y h1 h2
  rw [h1,h2,mul_sub]

theorem transport (h : Order A x v d f) (hu : A.Good u x)
    (he : ∀ᶠ y in 𝓝 x, v y = u y * w y) : Order A x w d f := by
  obtain ⟨a,ha,hf⟩ := h
  refine ⟨_,mul (pow hu d) ha,?_⟩
  filter_upwards [he,hf] with y h1 h2
  rw [h2,h1,mul_pow,mul_assoc,mul_left_comm]

end Order

end
end KT3.Jet
#print axioms KT3.Jet.inv
#print axioms KT3.Jet.Order.big
#print axioms KT3.Jet.Order.lower
#print axioms KT3.Jet.Order.times
#print axioms KT3.Jet.Order.cancel
#print axioms KT3.Jet.Order.diff
#print axioms KT3.Jet.Order.transport
