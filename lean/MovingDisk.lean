import MovingEquation
import LocalDisk

/-! # Normal-disk integrands from a pole in an adapted integration chart -/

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

/-- Geometric data independent of the pole and of the two test forms. -/
structure Field (Z : Type) [TopologicalSpace Z] (R : ℝ) where
  f : Z × ℂ → X
  hf : ContinuousOn f (cylinder Z R)
  hm : Set.MapsTo f (cylinder Z R) (domain Q j)
  ht : ∀ p ∈ cylinder Z R, Q.gradient (f p) Q.w ≠ 0
  center : ∀ x, f (x,0) ∈ Set.range i.val.base
  away : ∀ x z, z ≠ 0 → ‖z‖ < R → f (x,z) ∉ Set.range i.val.base
  vertical : Z × ℂ → ℂ →L[ℝ] H (q+1+1)
  h : Z × ℂ → Fin (2*(q+1)) → H (q+1+1)
  dv : ∀ x z, ‖z‖ < R → letI := bx.charted
    HasFDerivAt (fun t => (centers bx).chart j (f (x,t))) (vertical (x,z)) z
  cv : ContinuousOn vertical (cylinder Z R)
  ch : ContinuousOn h (cylinder Z R)
  first : Z → ℂ
  ne : ∀ x, first x ≠ 0
  normal : ∀ x z, Q.gradient (f (x,0)) (linear Q j (f (x,0)) (vertical (x,0) z)) =
    first x * z
  tangent : ∀ x k, Q.gradient (f (x,0)) (linear Q j (f (x,0)) (h (x,0) k)) = 0

namespace Field
variable {Q j} (D : Field Q j Z R)

def read (B : Z × ℂ → Form (H (q+1+1)) (2*(q+1)))
    (hb : ContinuousOn B (cylinder Z R)) (hp : 0 < R) (hi : ClosedEmbedding.Presentation i) :
    LocalDisk Z (H (q+1+1)) (q+1) R where
  w x z := Atlas.extend (eqn Q.a) (D.f (x,z))
  vertical := D.vertical
  h := D.h
  dw p := Q.differential (D.f p) (linear Q j (D.f p))
  u := B
  cv := D.cv
  ch := D.ch
  cd := Q.differential_continuousOn D.hf (fun _ hz => (D.hm hz).2)
    ((linear_continuousOn Q j).comp D.hf D.hm)
  cu := hb
  zero x := by
    have hx := (D.hm (show (x,(0 : ℂ)) ∈ cylinder Z R from
      ⟨trivial,mem_ball_zero_iff.mpr ((norm_zero (E := ℂ)).trans_lt hp)⟩)).2
    obtain ⟨y,hy⟩ := D.center x
    rw [← hy] at hx ⊢
    exact equation_zero Q hx
  avoid x z hn hz := equation_ne hi Q (D.hm
    (show (x,z) ∈ cylinder Z R from ⟨trivial,mem_ball_zero_iff.mpr hz⟩)).2
    (D.away x z hn hz)
  derive x z hz := by
    have h : (x,z) ∈ cylinder Z R := ⟨trivial,mem_ball_zero_iff.mpr hz⟩
    have hc : ContinuousAt D.f (x,z) := D.hf.continuousAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds h)
    exact hasFDerivAt_along Q j (f := fun t => D.f (x,t)) (D.hm h)
      (hc.comp (continuousAt_const.prodMk continuousAt_id)) (D.dv x z hz)
  first := D.first
  ne := D.ne
  linear x z := by rw [Q.differential_apply]; exact D.normal x z
  tangent x k := by rw [Q.differential_apply]; exact D.tangent x k

variable (a : PoleForm hi bx by') (u : HolOne bx)

def exterior (hp : 0 < R) :=
  D.read (fun p => (show Form (H (q+1+1)) ((2*q+1)+1) from wedge (Q.divided hi (D.f p) (linear Q j (D.f p)) a)
    (Q.ambientAnti (D.f p) (linear Q j (D.f p)) u)))
    (Q.exterior_continuousOn hi a D.hf (fun _ hz => (D.hm hz).2)
      ((linear_continuousOn Q j).comp D.hf D.hm) D.ht u) hp hi

def interior (hp : 0 < R) (β : Z × ℂ → Form (H (q+1+1)) 1)
    (hb : ContinuousOn β (cylinder Z R)) :=
  D.read (fun p => left (β p) (Q.divided hi (D.f p) (linear Q j (D.f p)) a))
    (Q.interior_continuousOn hi a D.hf (fun _ hz => (D.hm hz).2)
      ((linear_continuousOn Q j).comp D.hf D.hm) D.ht hb) hp hi

end Field
end MovingChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.MovingChart.Field.read
#print axioms KT3.SerreRestriction.MovingChart.Field.exterior
#print axioms KT3.SerreRestriction.MovingChart.Field.interior
