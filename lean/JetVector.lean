import JetMultiExpansionCorrection
import JetVanishVector
import JetMultiExpansionUnique

/-! # Product-coordinate formulation in arbitrary positive codimension -/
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

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}


abbrev PatchMap (ι : Type) [Fintype ι] (Y : TopCat.{0}) := Y → (ι → ℂ) → (ι → ℂ)

def localMap (A : Atlas Y) (p : Y) (u : PatchMap ι Y) :=
  fun z : (ComplexTangent.H (A.chart p).dim) × (ι → ℂ) => u ((A.chart p).e.symm z.1) z.2

def Regular (A : Atlas Y) (u : PatchMap ι Y) (p : Y) : Prop :=
  AnalyticAt ℂ (localMap A p u) ((A.chart p).e p,0)

def Tangent (A : Atlas Y) (V : Opens Y) (u : PatchMap ι Y) : Prop :=
  ∀ p, p ∈ V → Regular A u p ∧ u p 0 = 0 ∧
    HasFDerivAt (u p) (ContinuousLinearMap.id ℂ ((ι → ℂ))) 0

def Close (u v : (ι → ℂ) → (ι → ℂ)) (m : ℕ) : Prop :=
  (fun z => u z - v z) =O[𝓝 (0 : (ι → ℂ))] (fun z => ‖z‖ ^ (m+2))

abbrev Blocks (ι : Type) [Fintype ι] := ∀ d, Entries ι d → ℂ

def part (b : Blocks ι) (m : ℕ) (z : ι → ℂ) : ι → ℂ :=
  z + JetInverse.vectorCorrection (fun d (_ : ℂ) => b d) m (0,z)

def coeffAt (u : PatchMap ι Y) (p : Y) (d : ℕ) : Entries ι d → ℂ :=
  NormalExpansion.vectorTerms (fun z : ℂ × (ι → ℂ) => u p z.2 - z.2) d 0

def Term (b : Entries ι d → ℂ) (z : ι → ℂ) : ι → ℂ :=
  fun l => homogeneous b l (WithLp.toLp 2 z)

def Scaled (z : ℂ → ι → ℂ) (v : ι → ℂ) : Prop :=
  Tendsto (fun t : ℂ => t⁻¹ • z t) (𝓝[≠] 0) (𝓝 v)

omit [Nonempty ι] in
theorem part_apply (b : Blocks ι) (m : ℕ) (z : ι → ℂ) (l : ι) :
    part b m z l = z l + ∑ d ∈ Finset.range m, homogeneous (b d) l (WithLp.toLp 2 z) := by
  rw [part,Pi.add_apply,JetInverse.vectorCorrection_apply]

omit [Nonempty ι] in
theorem part_succ (b : Blocks ι) (m : ℕ) (z : ι → ℂ) :
    part b (m+1) z = part b m z + Term (b m) z := by
  ext l
  simp only [Pi.add_apply,part_apply,Finset.sum_range_succ,add_assoc,Term]

end
end KT3.VectorJet
#print axioms KT3.VectorJet.part_apply
#print axioms KT3.VectorJet.part_succ
