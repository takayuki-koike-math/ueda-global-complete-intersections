import ParallelPotentials
import ParallelLocalGauge
import TubeFrameLimit

/-! # A common linear family of parallel frames and its evaluation on the chosen subsequence -/
namespace KT3
open Filter Topology Set Step2Flat
open scoped ContDiff ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6200

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {x : E}
    {G K : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup K] [Module ℝ K]
    {α : G → E → Form E 1} {β : K → E → Form E 1}

structure ParallelFamily (U : Set E) (x : E) (α : G → E → Form E 1)
    (β : K → E → Form E 1) where
  T : ∀ g k, TubeFrame U (α g) (β k)
  P : G →ₗ[ℝ] E → ℂ
  Q : K →ₗ[ℝ] E → ℂ
  smoothP : ∀ g, ContDiffOn ℝ ∞ (P g) U
  smoothQ : ∀ k, ContDiffOn ℝ ∞ (Q k) U
  u : ∀ g k y, (T g k).u ((T g k).π y) = P g y
  v : ∀ g k y, (T g k).v y = Q k y
  phase : ∀ g k, (T g k).c = 1
  at_center : ∀ g k, (T g k).ε x = 1

namespace ParallelFamily

def frame (F : ParallelFamily U x α β) (g : G) (k : K) (c : ℂ) (hc : ‖c‖ = 1) :=
  (F.T g k).rotate c hc

theorem frame_center (F : ParallelFamily U x α β) (g : G) (k : K) (c : ℂ) (hc : ‖c‖ = 1) :
    (F.frame g k c hc).ε x = c := by
  rw [frame,TubeFrame.rotate_eval,F.at_center,mul_one]

private def precomp {W : Type} (P : G →ₗ[ℝ] W → ℂ) (π : E → W) :
    G →ₗ[ℝ] E → ℂ where
  toFun := fun g => P g ∘ π
  map_add' := by intro g h; rw [map_add]; rfl
  map_smul' := by intro a g; rw [map_smul]; rfl

/-- The first change of coordinates is the actual tubular projection.
Keep the projected primitive on its own domain. -/
def of_potentials {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : E → W} {φ : E → Z}
    {η : G →ₗ[ℝ] W → Form W 1} {θ : K →ₗ[ℝ] Z → Form Z 1}
    (P : ParallelPotentials (π x) η) (Q : ParallelPotentials (φ x) θ)
    (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ π U) (hq : ContDiffOn ℝ ∞ φ U)
    (mp : MapsTo π U P.U) (mq : MapsTo φ U Q.U)
    (pa : ∀ g y, y ∈ U → α g y = ANNS.FormPullback.pullback π (η g) y)
    (pb : ∀ k y, y ∈ U → β k y = -ANNS.FormPullback.pullback φ (θ k) y) :
    ParallelFamily U x α β where
  T g k :=
    { F := W
      W := P.U
      openW := P.ho
      π := π
      maps := mp
      smoothπ := hp
      u := P.u g
      v := Q.u k ∘ φ
      smoothu := P.smooth g
      smoothv := (Q.smooth k).comp hq mq
      pull := by
        intro y hy
        refine (pa g y hy).trans ?_
        exact congrArg (fun f : Form W 1 => f.compContinuousLinearMap (fderiv ℝ π y))
          (P.derivative g _ (mp hy))
      twist := by
        intro y hy
        refine (pb k y hy).trans (congrArg Neg.neg ?_)
        change ((θ k) (φ y)).compContinuousLinearMap (fderiv ℝ φ y) =
          dc (skew (Q.u k) ∘ φ) y
        rw [Q.derivative k _ (mq hy),dc_pull
          ((hq.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
          (((skew_smooth (Q.smooth k)).contDiffAt
            (Q.ho.mem_nhds (mq hy))).differentiableAt (by simp))]
      c := 1
      unit := norm_one }
  P := precomp P.u π
  Q := precomp Q.u φ
  smoothP g := (P.smooth g).comp hp mp
  smoothQ k := (Q.smooth k).comp hq mq
  u _ _ _ := rfl
  v _ _ _ := rfl
  phase _ _ := rfl
  at_center g k := by
    change (1 : ℂ) * Complex.exp (-(skew (P.u g) (π x) + skew (Q.u k ∘ φ) x)) = 1
    simp [skew,P.zero,Q.zero]

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Submodule ℂ H} {η : ℕ → H}
    {a : H → E → Form E 1} {d : V → E → Form E 1}
    (F : ParallelFamily U x a d) (L : OrthogonalLimit V η)
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ = 1) (hl : Tendsto c atTop (𝓝 1))

def evaluation (hl : Tendsto c atTop (𝓝 1))
    {S : Set E} (hS : IsCompact S) (hs : S ⊆ U) :
    FrameEvaluation L E U (fun n => a (L.b (L.φ n))) (fun n => d (L.parameter n)) S where
  T n := F.frame (L.b (L.φ n)) (L.parameter n) (c n) (hc n)
  x := id
  K := S
  compact := hS
  inside := Subset.rfl
  P := F.P
  Q := F.Q
  continuousP g := (F.smoothP g).continuousOn.mono hs
  continuousQ k := (F.smoothQ k).continuousOn.mono hs
  u := Eventually.of_forall fun n y _ => F.u _ _ y
  v := Eventually.of_forall fun n y _ => F.v _ _ y
  phase := hl.congr' (Eventually.of_forall fun n => by
    change c n = c n * (F.T _ _).c
    rw [F.phase,mul_one])

include hl in
theorem uniform [FiniteDimensional ℂ H] {S : Set E} (hS : IsCompact S) (hs : S ⊆ U) :
    TendstoUniformlyOn
      (fun n => (F.frame (L.b (L.φ n)) (L.parameter n) (c n) (hc n)).ε)
      (fun _ => 1) atTop S :=
  (F.evaluation L c hc hl hS hs).limit

end
end ParallelFamily
end
end KT3

#print axioms KT3.ParallelFamily.frame_center
#print axioms KT3.ParallelFamily.of_potentials
#print axioms KT3.ParallelFamily.evaluation
#print axioms KT3.ParallelFamily.uniform
