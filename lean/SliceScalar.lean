import SliceSolutions

/-! # The restricted coefficients as a rank-one family of Lemma 2.4

Fin 1 has a single monomial in each degree. Reading its coefficient
recovers the scalar series in Section 3 with precisely the same indexing.
The ambient equations suffice to identify a second solution with this one.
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
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ} {J : Type} {U : J → Opens Y}

def scalarFamily (F : Coefficients U (Fin (r+1))) (v : H r) : Coefficients U (Fin 1) :=
  fun d s _ => sliceCoeff F s.1 s.2.1 v d

theorem scalarFamily_blocks (F : Coefficients U (Fin (r+1))) (v : H r)
    (j : J) (p : Y) (d : ℕ) (a : Entries (Fin 1) d) :
    blocks (scalarFamily F v) j p d a = sliceCoeff F j p v d := by
  by_cases hp : p ∈ U j
  · rw [blocks,JetEquations.value,dite_eq_left hp]
    rfl
  · simp [blocks,JetEquations.value,hp,sliceCoeff,Term,homogeneous,block,coeff]

theorem scalarFamily_hol {F : Coefficients U (Fin (r+1))}
    (h : Holomorphic A F) (v : H r) : Holomorphic A (scalarFamily F v) := by
  intro j p hp d a
  simp only [scalarFamily_blocks]
  exact sliceCoeff_good h hp v d

theorem scalar_indices (k : ℕ) : indices (Fin 1) k = {fun _ => k} := by
  ext a
  rw [mem_indices,Fintype.sum_unique,Finset.mem_singleton]
  exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i default]; exact h,
    fun h => by rw [h]⟩

theorem scalarFamily_truncated (F : Coefficients U (Fin (r+1))) (v : H r)
    (m : ℕ) (j : J) (p : Y) (t : H 1) (l : Fin 1) :
    truncated (scalarFamily F v) m j p t l =
      t 0 + ∑ d ∈ Finset.range m, sliceCoeff F j p v d * t 0^(d+2) := by
  rw [truncated,part_apply,Subsingleton.elim l 0]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hk : (fun _ : Fin 1 => d+2) ∈ indices (Fin 1) (d+2) := by
    rw [scalar_indices]
    exact Finset.mem_singleton_self _
  rw [homogeneous,block,scalar_indices,Finset.sum_singleton,mono,Fintype.prod_unique,
    coeff,dite_eq_left hk,scalarFamily_blocks]
  rfl

theorem Cover.equations_unique [CompactSpace Y] [ConnectedSpace Y]
    {D : LineAtlas i r} (P : Cover D n U) (hi : ClosedEmbedding.Presentation i)
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv) {F G : Coefficients U (Fin r)}
    (hf : P.Equations F) (hg : P.Equations G) : F = G := by
  by_cases hr : r = 0
  · subst r
    funext d s a
    exact Fin.elim0 a.1
  let : NeZero r := ⟨hr⟩
  exact VectorJet.formal_unique cov (P.coherent cov).closed (P.characters cov nt)
    (P.formal_of_equations hi hf) (P.formal_of_equations hi hg)

end
end KT3.CI

#print axioms KT3.CI.scalarFamily_blocks
#print axioms KT3.CI.scalarFamily_hol
#print axioms KT3.CI.scalar_indices
#print axioms KT3.CI.scalarFamily_truncated
#print axioms KT3.CI.Cover.equations_unique
