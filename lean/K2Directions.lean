import K2Inverse

/-! # Directional exponential bounds suffice for any radial solution -/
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
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}

open JetEquations ANNS.ChapterIII.PowerSeries


/-- Uniformization only uses homogeneity and radiality. No condition on
the twisting character is necessary once the family is chosen. -/
theorem k2_uniform {F : Coefficients U (Fin (r+1))}
    (hr : ∀ j p, p ∈ U j → ∀ d (w : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) w = c • w)
    {Ω : Set (H r)} (ho : IsOpen Ω) (hn : Ω.Nonempty)
    (hb : ∀ v ∈ Ω, ∃ C : ℝ, 1 ≤ C ∧ ∀ j p, p ∈ U j → ∀ d, ‖sliceCoeff F j p v d‖ ≤ C^(d+1)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j p, p ∈ U j → ∀ d a, ‖blocks F j p d a‖ ≤ B^(d+1) := by
  let I := Σ j, ↥(U j)
  have hh := affine_uniform (c := fun w : I => scalarCoeffs F w.1 w.2.val) ho hn (by
    intro v hv
    obtain ⟨C,hC,hc⟩ := hb v hv
    refine ⟨C,hC,fun w d => ?_⟩
    have hs := hc w.1 _ w.2.property d
    rw [sliceCoeff,k2_term (hr w.1 _ w.2.property d),Pi.smul_apply,smul_eq_mul,ray_zero,
      mul_one] at hs
    rw [scalar_block]
    exact hs)
  obtain ⟨B,hB,hh⟩ := hh
  refine ⟨B,hB,?_⟩
  rintro j p hp d ⟨l,a,ha⟩
  have eq (w : W (Fin (r+1))) : block (coeff (blocks F j p d) l) (d+2) w =
      block (scalarCoeffs F j p) (d+1) w * w l := by
    rw [scalar_block]
    exact congrFun (k2_term (hr j p hp d) (WithLp.ofLp w)) l
  have ht := Directions.component_coefficient (hh ⟨j,p,hp⟩ d) l eq a (mem_indices.mp ha)
  simpa only [coeff,dite_eq_left ha] using ht

namespace Selection
variable [T2Space X] [T2Space Y] [CompactSpace Y] {T : Opens X} (S : Selection D (n+1) T)
    {F : Coefficients S.base (Fin (r+1))}

theorem k2_of_directions (hi : ClosedEmbedding.Presentation i)
    (hf : Formal A S.main.changes.coordinates F)
    (hr : ∀ j p, p ∈ S.base j → ∀ d (w : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) w = c • w)
    (hb : ∀ v : H r, ∃ C : ℝ, 1 ≤ C ∧ ∀ j p, p ∈ S.base j → ∀ d,
      ‖sliceCoeff F j p v d‖ ≤ C^(d+1)) : FirstDivisor i D.s := by
  obtain ⟨B,hB,h⟩ := k2_uniform hr isOpen_univ Set.univ_nonempty (fun v _ => hb v)
  have sub (j : Fin S.count) : S.inner j ≤ S.base j := fun _ hp => S.inside j (subset_closure hp)
  exact S.k2_first hi hf (fun j p hp => hr j p (sub j hp))
    ⟨B,hB,fun j p hp => h j p (sub j hp)⟩

end Selection

end
end KT3.CI
#print axioms KT3.CI.k2_uniform
#print axioms KT3.CI.Selection.k2_of_directions
