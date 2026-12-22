import K2Tower
import K2AlignPost
import K2EstimatePivot

/-! # Prescribing the top inverse coefficient by a parallel polynomial -/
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

omit [Nonempty ι] in
theorem parallel_choice (cov : iSup U = ⊤) (cl : Cech.Closed N) (hp : p ∈ U j)
    (v : Entries ι d → ℂ) :
    ∃ H : J → Y → Entries ι d → ℂ, ParallelJet N H ∧ (Resonant cov cl d → H j p = v) := by
  by_cases hz : Resonant cov cl d
  · obtain ⟨a,ha,ht,h1⟩ := pivot_section cov (negative_closed cl (d+1)) hz hp
    refine ⟨fun k y b => a k y * v b,⟨?_,?_⟩,fun _ => ?_⟩
    · intro k y hy
      filter_upwards [ha _ _ hy] with z he
      rw [he]
    · intro k l y hk hl b
      have e := ht k l y hk hl
      rw [negative_transition] at e
      rw [← mul_assoc,e]
    funext b
    exact (congrArg (· * v b) h1).trans (one_mul _)
  exact ⟨fun _ _ _ => 0,⟨fun _ _ _ => Eventually.of_forall fun _ => rfl,
    fun _ _ _ _ _ _ => mul_zero _⟩,fun h => (hz h).elim⟩

namespace Stage

theorem next_of_match (s : Stage A B m) (t : Stage A B (m+1))
    (he : ∀ j y, y ∈ U j → ∀ e, e < m → coeffAt (t.u j) y e = coeffAt (s.u j) y e) :
    Follows s t := by
  intro j y hy
  exact close_coeff (t.inv j).1 (s.inv j).1 hy
    (inverse_contact t.valid.tangent s.valid.tangent t.inv s.inv hy
      (coeff_close (t.valid.tangent j) (s.valid.tangent j) hy (he j y hy)))

theorem assemble (s₀ : Stage A B 0)
    (step : ∀ (m : ℕ) (s : Stage A B m), ∃ t : Stage A B (m+1),
      Follows s t ∧ (Resonant cov cl m → coeffAt (t.a j₀) p₀ m = 0)) :
    ∃ F, Formal A B F ∧ Centered cov cl j₀ p₀ F := by
  choose g hg using step
  let s (m : ℕ) : Stage A B m := Nat.rec (motive := fun t => Stage A B t) s₀ g m
  exact diagonal s (fun m => (hg m (s m)).1) (fun m => (hg m (s m)).2)

end Stage

end K2

end
end KT3.CI
#print axioms KT3.CI.K2.parallel_choice
#print axioms KT3.CI.K2.Stage.next_of_match
#print axioms KT3.CI.K2.Stage.assemble
