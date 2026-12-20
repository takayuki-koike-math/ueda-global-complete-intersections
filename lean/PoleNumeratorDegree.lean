import PoleScalarReading
import ParallelPatch
import TransversePoint

/-! # Full holomorphic degree of the smooth polar numerator

All real holomorphic coordinate covectors are exhibited, in the order
of the canonical blade. The remaining factor has degree q.
-/
namespace KT3
open Step2Flat
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open Bidegree.WithFrame Positivity ExteriorAlgebra
open SerreTube ANNS.ScalarExteriorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n p k r : ℕ}

theorem FullDegree.cons {l : List (Form E 1)} {u : Form E p}
    (h : FullDegree l u) (α : Form E 1) : FullDegree (α :: l) (left α u) := by
  obtain ⟨m,γ,e,rfl⟩ := h
  subst p
  exact ⟨m,γ,rfl,rfl⟩

namespace SerreTube
variable (L : E ≃L[ℝ] H n)

omit [FiniteDimensional ℝ E] in
theorem read_chartOne (j : Fin n) :
    readAlt L 1 (gen .hol (Pi.basisFun ℂ _ j)) = chartOne L.toContinuousLinearMap j := by
  ext t
  have h := readAlt_one L (letter .hol (Pi.basisFun ℂ _ j)) (t 0)
  rw [Frame.hol,oneToLinear_apply] at h
  have ht : (fun _ : Fin 1 => t 0) = t := funext fun i => congrArg t (Subsingleton.elim _ _)
  rw [ht] at h
  refine h.trans ?_
  rw [Pi.basisFun_apply,single_dotProduct,one_mul]
  rfl

theorem read_full_word (s : Fin r → Fin n) (w : Alg n) :
    FullDegree (List.ofFn (fun t => chartOne L.toContinuousLinearMap (s t)))
      (readAlt L (k+r) (word .hol (fun t => Pi.basisFun ℂ _ (s t)) * w)) := by
  induction r with
  | zero =>
    rw [word_zero,one_mul,List.ofFn_zero]
    exact ⟨_,_,rfl,rfl⟩
  | succ r ih =>
    rw [List.ofFn_succ,word,ιMulti_succ_apply,mul_assoc,← Nat.add_assoc,readAlt_prepend]
    have h := (ih (Fin.tail s)).cons (chartOne L.toContinuousLinearMap (s 0))
    rw [← read_chartOne L (s 0)] at h ⊢
    exact h

theorem read_full (w : Alg n) :
    FullDegree (List.ofFn (chartOne L.toContinuousLinearMap))
      (readAlt L (k+n) (monomial (fullIndex n) (emptyIndex n) * w)) := by
  have he : (selector (fullIndex n)).row = Pi.basisFun ℂ (Fin n) :=
    funext fun i => selector_row (fullIndex n) i
  rw [monomial,he,word_zero,mul_one]
  exact read_full_word L id w

end SerreTube
end
end KT3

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

variable {X Y : TopCat.{0}}
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover ANNS.ChartTangentMaps
variable (Q R : ResidueStalks.Patch i bx by') (j k : chartIndex bx)
  {x : X} {z : H (q+1+1)}
variable (a : PoleForm hi bx by')

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Positivity

theorem numerator_full_at (hx : x ∈ domain Q j) :
    FullDegree (List.ofFn (chartOne (fderiv ℝ (φ Q j) (chosen bx j x))))
      (numerator hi Q j a (chosen bx j x)) := by
  let d := Q.poleDisplay hi
  have ht : a.val ⟨d,le_top⟩ 0 ∈ degree d.domain d.dim q := Presentation.Form.degree a d le_top 0
  have hm : 2*(q+1) = q+(q+1+1) := by omega
  rw [derivative Q j hx,numerator_at hi Q j a hx,Presentation.Form.point_eq a (Q.poleDisplay hi)
    le_top hx.2,Presentation.Display.atPoint]
  have he : a.val ⟨Q.poleDisplay hi,le_top⟩ 0 =
      TopSlot.dz d.domain * TopSlot.strip q (a.val ⟨d,le_top⟩ 0) := (TopSlot.join_strip ht).symm
  rw [he,wedge_eval,LaurentFamily.Transverse.eval_dz (d.to_domain hx.2)]
  have h := read_full (k := q) (linear Q j x)
    (evaluate d.domain (d.e x) (TopSlot.strip q (a.val ⟨d,le_top⟩ 0)))
  rw [← hm] at h
  exact h

theorem numerator_full (hz : z ∈ T Q j) :
    FullDegree (List.ofFn (chartOne (fderiv ℝ (φ Q j) z))) (numerator hi Q j a z) := by
  have hx : (chosen bx j).symm z ∈ domain Q j := ⟨(chosen bx j).map_target hz.1,hz.2⟩
  have h := numerator_full_at hi Q j a hx
  rw [(chosen bx j).right_inv hz.1] at h
  exact h

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.numerator_full_at
#print axioms KT3.SerreRestriction.PoleChart.numerator_full
#print axioms KT3.FullDegree.cons
#print axioms KT3.SerreTube.read_chartOne
#print axioms KT3.SerreTube.read_full_word
#print axioms KT3.SerreTube.read_full
