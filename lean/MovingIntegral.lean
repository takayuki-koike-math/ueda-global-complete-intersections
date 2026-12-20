import MovingDisk
import PatchPoleFactor
import LocalLimit
import ExteriorPrimitive

/-! # Sphere integrals of the actual local pole in the two boundary conventions -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)

open ANNS.ChapterIII.ComplexTangent KT3.Normal
set_option synthInstance.maxSize 65536
namespace MovingChart
variable (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)
    {Z : Type} [TopologicalSpace Z] {R : ℝ}

namespace Field
open MeasureTheory
variable {Q j} (D : Field Q j Z R) (a : PoleForm hi bx by') (u : HolOne bx)
    (hp : 0 < R) (β : Z × ℂ → Form (H (q+1+1)) 1) (hb : ContinuousOn β (cylinder Z R))

def pole (p : Z × ℂ) :=
  (Atlas.extend (eqn Q.a) (D.f p))⁻¹ • Q.coefficient hi (D.f p) (linear Q j (D.f p)) a

def speed (s : ℝ) (x : Z) (t : ℝ) :=
  D.vertical (x,s • dir t) (s • (Complex.I * dir t))

def outside (s : ℝ) (x : Z) (t : ℝ) : ℂ :=
  let p := (x,s • dir t)
  wedge (D.pole hi a p) (Q.ambientAnti (D.f p) (linear Q j (D.f p)) u)
    (Matrix.vecCons (-D.speed s x t) (D.h p))

def inside (s : ℝ) (x : Z) (t : ℝ) : ℂ :=
  let p := (x,s • dir t)
  left (β p) (D.pole hi a p) (Matrix.vecCons (D.speed s x t) (D.h p))

variable {s : ℝ}

theorem outside_eq (hs : 0 ≤ s) (hr : s < R) (x : Z) (t : ℝ) :
    D.outside hi a u s x t = (D.exterior hi a u hp).exterior s x t := by
  let p := (x,s • dir t)
  have h : p ∈ cylinder Z R := ⟨trivial,mem_ball_zero_iff.mpr ((angular_norm hs t).trans_lt hr)⟩
  unfold outside pole
  dsimp only
  rw [Q.pole_factor hi _ a (D.hm h).2 (D.ht p h),polar_boundary]
  rfl

private theorem inner_form {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (b d : Form E 1) (g : Form E n) (w : ℂ) :
    left b (w⁻¹ • left d g) = -w⁻¹ • left d (left b g) := by
  rw [left_smul_form,left_anticomm]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.neg_apply,smul_eq_mul]
  ring

theorem inside_eq (hs : 0 ≤ s) (hr : s < R) (x : Z) (t : ℝ) :
    D.inside hi a β s x t = (D.interior hi a hp β hb).positive s x t := by
  let p := (x,s • dir t)
  have h : p ∈ cylinder Z R := ⟨trivial,mem_ball_zero_iff.mpr ((angular_norm hs t).trans_lt hr)⟩
  unfold inside pole
  dsimp only
  rw [Q.pole_factor hi _ a (D.hm h).2 (D.ht p h)]
  exact congrArg (fun a : Form (H (q+1+1)) (2*q+1+1+1) =>
    a (Matrix.vecCons (D.speed s x t) (D.h p)))
    (inner_form (β p) (Q.differential (D.f p) (linear Q j (D.f p)))
      (Q.divided hi (D.f p) (linear Q j (D.f p)) a) (Atlas.extend (eqn Q.a) (D.f p)))

variable [MeasurableSpace Z] [LocallyCompactSpace Z] [FirstCountableTopology Z]
    [OpensMeasurableSpace Z] [CompactSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]

theorem outside_limit :
    Tendsto (LocalDisk.periodIntegral μ (D.outside hi a u)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, (D.exterior hi a u hp).center x ∂μ)) := by
  apply ((D.exterior hi a u hp).exterior_period_limit μ hp).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with s hs hr
  exact congrArg (fun g : Z → ℝ → ℂ => ∫ p : Z × ℝ, g p.1 p.2 ∂LocalDisk.periodMeasure μ)
    (funext fun x => funext fun t => (D.outside_eq hi a u hp (le_of_lt hs) hr x t).symm)

theorem inside_limit :
    Tendsto (LocalDisk.periodIntegral μ (D.inside hi a β)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ x, (D.interior hi a hp β hb).center x ∂μ)) := by
  apply ((D.interior hi a hp β hb).positive_period_limit μ hp).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with s hs hr
  exact congrArg (fun g : Z → ℝ → ℂ => ∫ p : Z × ℝ, g p.1 p.2 ∂LocalDisk.periodMeasure μ)
    (funext fun x => funext fun t => (D.inside_eq hi a hp β hb (le_of_lt hs) hr x t).symm)

end Field
end MovingChart
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.MovingChart.Field.outside_eq
#print axioms KT3.SerreRestriction.MovingChart.Field.inside_eq
#print axioms KT3.SerreRestriction.MovingChart.Field.outside_limit
#print axioms KT3.SerreRestriction.MovingChart.Field.inside_limit
