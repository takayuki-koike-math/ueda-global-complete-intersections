import K2Growth

/-! # Finite order in the scalar complete intersection case of K2 -/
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


open K2 KT3.JetEquations
local notation "pc" => PowerSeries.coeff

variable {D : LineAtlas i (r+1)} {F : Coefficients U (Fin (r+1))}

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback Descent Descent.Frame
namespace Selection
variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    {T : Opens X} (S : Selection D (n+1) T)

variable [T2Space X] [SecondCountableTopology X]
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+1+(r+1))) (by' : A.Pure (n+1))
    (tr : IsTransverse i bx D.s) (hinf : InfiniteType i D.s)
    (d : ℕ) (hd : 0 < d) (ht : d • Intersection.restrictLine i (lineClass D.M D.inv) = 0)

include S hi bx by' tr hinf d hd ht

/-- At any chosen pivot one obtains a single normalized formal inverse,
a simultaneous bound for its coefficients and actual inverse coordinates.
Finite order one and rank one are allowed. -/
theorem torsion_realization {j₀ : Fin S.count} {p₀ : Y} (hp : p₀ ∈ S.base j₀) :
    ∃ F, Formal A S.main.changes.coordinates F ∧
      Centered S.middle_cov (S.main.coherent S.middle_cov).closed j₀ p₀ F ∧
      (∃ B : ℝ, 1 ≤ B ∧ ∀ j p, p ∈ S.base j → ∀ e a, ‖blocks F j p e a‖ ≤ B^(e+1)) ∧
      ∃ u, S.Realizes F u := by
  have he : Topology.IsEmbedding (show Y → X from i.val.base) := hi.closed.isEmbedding
  let : SecondCountableTopology Y := he.secondCountableTopology
  obtain ⟨F,hf,hc⟩ := of_infinite_type S.main S.middle_cov hi bx by' tr hinf hp
  have hr := S.main.k2_radial S.middle_cov hf hp hc
  obtain ⟨B,hB,h⟩ := k2_uniform hr isOpen_univ Set.univ_nonempty
    (fun v _ => S.k2_growth d hd ht hf hp hc v)
  have sub (j : Fin S.count) : S.inner j ≤ S.base j := fun _ hy => S.inside j (subset_closure hy)
  exact ⟨F,hf,hc,⟨B,hB,h⟩,S.k2_inverse hi hf (fun j p h' => hr j p (sub j h'))
    ⟨B,hB,fun j p h' => h j p (sub j h')⟩⟩

theorem torsion_flat : FlatNear i D.M := by
  obtain ⟨p⟩ := (inferInstance : Nonempty Y)
  have cov : iSup S.base = ⊤ := S.middle_cov
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show p ∈ iSup S.base by rw [cov]; trivial)
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := S.torsion_realization hi bx by' tr hinf d hd ht hj
  exact h.flat

theorem torsion_first : FirstDivisor i D.s :=
  (S.torsion_flat hi bx by' tr hinf d hd ht).first_divisor

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.torsion_realization
#print axioms KT3.CI.Selection.torsion_flat
#print axioms KT3.CI.Selection.torsion_first
