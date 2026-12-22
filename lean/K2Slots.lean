import K2Convolution
import SliceRadialBounds

/-! # Degree indexing for scalar tests of the common factor -/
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
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open KT3.JetEquations KT3.FlatPicard

namespace K2
variable {ι : Type} [Fintype ι] [Nonempty ι] {N : Edges U Torus}
    {B : Coordinates N ι} {F : Coefficients U ι} {d : ℕ}
    {cov : iSup U = ⊤} {cl : Cech.Closed N} {j₀ : J} {p₀ : Y}

def slot (F : Coefficients U (Fin (r+1))) (v : H r) (j : J) (p : Y) (l : ℕ) : ℂ :=
  if l = 1 then 1 else sliceCoeff F j p v (l-2)

variable (F : Coefficients U (Fin (r+1))) (v : H r) (j : J) (p : Y)

theorem slot_succ (d : ℕ) : slot F v j p (d+2) = sliceCoeff F j p v d := by
  simp [slot]

theorem slot_one : slot F v j p 1 = 1 := by simp [slot]

theorem slot_sum (m : ℕ) (t : ℂ) :
    (seriesPoly (slot F v j p) (m+1)).eval t =
      t + ∑ e ∈ Finset.range m, sliceCoeff F j p v e * t^(e+2) := by
  rw [seriesPoly_eval]
  induction m with
  | zero => simp [slot_one]
  | succ m ih =>
    have he : Finset.Icc 1 (m+1+1) = insert (m+2) (Finset.Icc 1 (m+1)) := by
      ext b
      simp only [Finset.mem_insert,Finset.mem_Icc]
      omega
    rw [he,Finset.sum_insert (by simp),ih,Finset.sum_range_succ,slot_succ]
    abel

theorem slot_eval (d : ℕ) (t : ℂ) :
    (seriesPoly (slot F v j p) (d+2)).eval t =
      truncated F (d+1) j p (t • ray v) 0 := by
  rw [truncated_slice]
  exact slot_sum F v j p (d+1) t

theorem slot_good (h : Holomorphic A F) (hp : p ∈ U j) (l : ℕ) :
    A.Good (fun y => slot F v j y l) p := by
  by_cases h1 : l = 1
  · simp only [h1,slot_one]
    exact analyticAt_const
  simp only [slot,ite_eq_right h1]
  exact sliceCoeff_good h hp v _

end K2

end
end KT3.CI
#print axioms KT3.CI.K2.slot_succ
#print axioms KT3.CI.K2.slot_one
#print axioms KT3.CI.K2.slot_sum
#print axioms KT3.CI.K2.slot_eval
#print axioms KT3.CI.K2.slot_good
