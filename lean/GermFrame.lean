import ParallelPatch

/-! # A normalized parallel frame from two local primitive germs -/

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
    {U : Set E} {α β : E → Form E 1} {p : ℕ}

open ANNS
namespace TubeFrame
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The smooth changes of coordinates and the identities for both potentials
need only hold as germs. The first change is the projection to the base; the
second reads the ambient primitive in the chosen integration chart. -/
theorem of_germs {x : E} (hx : U ∈ 𝓝 x) {π : E → F} {φ : E → G}
    {η : F → Form F 1} {θ : G → Form G 1}
    (hπ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ π y)
    (hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (hp : α =ᶠ[𝓝 x] FormPullback.pullback π η)
    (hq : β =ᶠ[𝓝 x] -(FormPullback.pullback φ θ))
    {u : F → ℂ} {v : G → ℂ} (hu : u (π x) = 0) (hv : v (φ x) = 0)
    (hu' : ∀ᶠ z in 𝓝 (π x), ContDiffAt ℝ ∞ u z ∧ η z = dc (skew u) z)
    (hv' : ∀ᶠ z in 𝓝 (φ x), ContDiffAt ℝ ∞ v z ∧ θ z = dc (skew v) z)
    (a : ℂ) (ha : ‖a‖ = 1) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ T : TubeFrame W α β, T.ε x = a := by
  obtain ⟨S,hS,ho,hm⟩ := mem_nhds_iff.mp hu'
  have h₁ := hπ.self_of_nhds.continuousAt.eventually (ho.eventually_mem hm)
  have h₂ := hφ.self_of_nhds.continuousAt.eventually hv'
  obtain ⟨W,hW,hopen,hmem⟩ := mem_nhds_iff.mp
    (inter_mem hx (h₁.and (h₂.and (hπ.and (hφ.and (hp.and hq))))))
  have hy {y : E} (h : y ∈ W) := (hW h).2
  let T : TubeFrame W α β :=
    { F := F
      W := S
      openW := ho
      π := π
      maps := fun _ h => (hy h).1
      smoothπ := fun _ h => (hy h).2.2.1.contDiffWithinAt
      u := u
      v := v ∘ φ
      smoothu := fun _ h => (hS h).1.contDiffWithinAt
      smoothv := fun y h => ((hy h).2.1.1.comp y (hy h).2.2.2.1).contDiffWithinAt
      pull := by
        intro y h
        refine (hy h).2.2.2.2.1.trans ?_
        exact congrArg (fun A : Form F 1 => A.compContinuousLinearMap (fderiv ℝ π y))
          (hS (hy h).1).2
      twist := by
        intro y h
        obtain ⟨_,⟨hd,he⟩,_,hφ,_,hh⟩ := hy h
        have hd' : DifferentiableAt ℝ (skew v) (φ y) :=
          ((Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ hd).sub hd).differentiableAt
            (by simp)
        refine hh.trans (congrArg Neg.neg ?_)
        change (θ (φ y)).compContinuousLinearMap (fderiv ℝ φ y) = dc (skew v ∘ φ) y
        rw [he,dc_pull (hφ.differentiableAt (by simp)) hd']
      c := a
      unit := ha }
  refine ⟨W,hopen,hmem,fun _ h => (hW h).1,T,?_⟩
  change a * Complex.exp (-(skew u (π x) + skew (v ∘ φ) x)) = a
  simp [skew,hu,hv]

end TubeFrame
end
end KT3
#print axioms KT3.TubeFrame.of_germs
