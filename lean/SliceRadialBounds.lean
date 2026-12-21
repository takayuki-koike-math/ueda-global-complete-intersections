import SliceRadialFactor
import SliceDisk

/-! # The coefficients in the restricted inverse transformation of Section 3

The coefficient at order d+2 is the first component evaluated at (1,v).
By the common-factor lemma it is the restriction of a homogeneous block
of degree d+1. All its coefficients are holomorphic on the same chart.
-/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section

open KT3.JetEquations
open KT3.SerreRestriction.StepTwo.ProductCover (jet_vanish)
open Radial
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n d m : ℕ}
    {D : LineAtlas i (r+1)} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y}

def sliceCoeff (F : Coefficients U (Fin (r+1))) (j : J) (p : Y) (v : H r) (d : ℕ) : ℂ :=
  Term (blocks F j p d) (ray v) 0

theorem sliceCoeff_good {F : Coefficients U (Fin (r+1))} (h : Holomorphic A F)
    (hj : p ∈ U j) (v : H r) (d : ℕ) :
    A.Good (fun y => sliceCoeff F j y v d) p := by
  let c := (A.chart p).e
  refine Finset.analyticAt_fun_sum (indices (Fin (r+1)) (d+2))
    (f := fun k z => coeff (blocks F j (c.symm z) d) 0 k * mono k (WithLp.toLp 2 (ray v))) ?_
  intro k hk
  simp only [coeff,dite_eq_left hk]
  exact AnalyticAt.mul (h j p hj d (0,⟨k,hk⟩)) analyticAt_const

theorem truncated_slice (F : Coefficients U (Fin (r+1))) (m : ℕ) (j : J) (p : Y)
    (v : H r) (z : ℂ) :
    truncated F m j p (z • ray v) 0 =
      z + ∑ d ∈ Finset.range m, sliceCoeff F j p v d * z^(d+2) := by
  rw [truncated_ray,ray_zero,mul_one]
  rfl

/-- Pack the coefficients of all degrees into the ANNS indexing convention. -/
def scalarCoeffs (F : Coefficients U (Fin (r+1))) (j : J) (p : Y)
    (k : Fin (r+1) → ℕ) : ℂ := commonCoeff F j p ((∑ l, k l) - 1) k

theorem scalar_block (F : Coefficients U (Fin (r+1))) (j : J) (p : Y) (d : ℕ)
    (b : W (Fin (r+1))) :
    block (scalarCoeffs F j p) (d+1) b = block (commonCoeff F j p d) (d+1) b := by
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [scalarCoeffs,mem_indices.mp hk,Nat.add_sub_cancel]

namespace Cover
variable [CompactSpace Y] [ConnectedSpace Y] (P : Cover D n U)
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv)
    {F : Coefficients U (Fin (r+1))} (hF : Formal A P.changes.coordinates F)

include cov nt hF

theorem component_block (hj : p ∈ U j) (d : ℕ) (a : Fin (r+1)) (b : W (Fin (r+1))) :
    block (coeff (blocks F j p d) a) (d+2) b =
      block (scalarCoeffs F j p) (d+1) b * b a := by
  rw [scalar_block]
  exact congrFun (P.common_factor cov nt hF d hj (WithLp.ofLp b)) a

theorem sliceCoeff_block (hj : p ∈ U j) (v : H r) (d : ℕ) :
    sliceCoeff F j p v d = block (scalarCoeffs F j p) (d+1) (WithLp.toLp 2 (ray v)) := by
  rw [scalar_block,sliceCoeff,P.common_factor cov nt hF d hj,Pi.smul_apply,smul_eq_mul,
    ray_zero,mul_one]

end Cover
end
end KT3.CI

#print axioms KT3.CI.sliceCoeff_good
#print axioms KT3.CI.truncated_slice
#print axioms KT3.CI.scalar_block
#print axioms KT3.CI.Cover.component_block
#print axioms KT3.CI.Cover.sliceCoeff_block
