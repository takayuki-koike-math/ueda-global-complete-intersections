import GaugeDirection
import ResiduePairing
import GreenCorrection
import StokesLimit

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
/-!
# The reduction in the normal-power case of Proposition 4.1

Keep the geometry in the hypotheses. The residue functional below is
not required to be nonzero. Its value is determined by exactness and
the Hodge/Serre comparisons after the limiting direction is found.
-/
namespace KT3
noncomputable section
variable {H U W : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Submodule ℂ H}

/-- Outputs required of the geometric construction at a chosen residue class.
The sign corresponds to the boundary orientation in Step 3. -/
structure TubeData (U W : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {η : ℕ → H}
    (L : OrthogonalLimit A η) (pair : ℂ) where
  tube : TubeStokes U W (L.b ∘ L.φ)
  radial : ℝ → ℂ
  holomorphicTerm : ℂ
  bidegree : holomorphicTerm = 0
  independent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), radial ε = tube.boundary L.v tube.ξ
  residue : Tendsto radial (𝓝[>] (0 : ℝ))
    (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * (pair - holomorphicTerm)))

variable {F P Q Z K T : Type} [AddCommGroup F] [Module ℂ F]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ H]

theorem residue_obstruction {η : ℕ → H} (L : OrthogonalLimit A η)
    (r : HodgeRestriction F H P Q A) (D : ResidueDuality P Q Z K T r.classes)
    (construct : ∀ ξ : Z, Nonempty (TubeData U W L
      (D.serreY (D.residue ξ) (r.hodgeY L.v)))) : False := by
  obtain ⟨ξ,hξ⟩ := r.residue_pairing D L.v_mem L.v_unit
  obtain ⟨t⟩ := construct ξ
  exact L.stokes_contradiction t.tube t.independent t.residue hξ t.bidegree

namespace Laurent
variable {Y : TopCat.{0}} [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y]
  {E J B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype B]
  {d : ℕ} {S : Set (ChartPair E J)} {I : Set J} {R ρ₀ : ℝ}
  {G : Type} [AddCommGroup G]

/-- A realization of the analytic counterexamples in the chosen geometric
cover. The class of the normal cocycle must be independent of the sequence. -/
structure PowerModel (Y : TopCat.{0}) (B : Type) (d : ℕ) (X : Countersequence S I ρ₀)
    (R : ℝ) (normal : Cech.Class Y Torus) extends LocalModel Y B d X R where
  N : Edges inner Torus
  closedN : Cech.Closed N
  normalClass : Cech.classOf total N closedN = normal
  power : ∀ n, edge n = (-(↑(X n).m : ℤ)) • N

/-- The parameter is the class from the actual normalized sequence.
Analytic geometry of the tube must work for arbitrary starting classes ξ. -/
theorem power_bound_reduction (hb : InnerBounded S I) (hR : 0 < R) (hr : 0 < ρ₀)
    (hd : ∀ r, 0 < r → r ≤ ρ₀ → MixedCover S I R r)
    (atlas : ComplexGeometry.Atlas Y)
    (toForm : Cech.Class Y ℝ →ₗ[ℝ] H) (gauge : H → Cech.Class Y Torus)
    (hodge : ∀ z, gauge (toForm z) = onClass Y turn z)
    (restrict : G →+ Cech.Class Y Torus)
    (extend : ∀ v ∈ A, ∃ g, restrict g = gauge v)
    (normal : Cech.Class Y Torus) (noExt : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • normal)
    (r : HodgeRestriction F H P Q A) (D : ResidueDuality P Q Z K T r.classes)
    (model : ∀ X : Countersequence S I ρ₀, PowerModel Y B d X R normal)
    (construct : ∀ (X : Countersequence S I ρ₀) (φ : ℕ → ℕ) (b : B → ℂ) (η : ℕ → H),
      (model X).toLocalModel.Normalized φ b → Tendsto η atTop (𝓝 0) →
      (∀ n, gauge (η n) = (model X).toLocalModel.cls (φ n)) →
      ∀ (L : OrthogonalLimit A η) (ξ : Z), Nonempty
        (TubeData U W L (D.serreY (D.residue ξ) (r.hodgeY L.v)))) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ PowerBound S C ρ := by
  apply power_bound_of_no_sequence hb hR hr hd
  constructor
  intro X
  let M := model X
  have hn : ∀ m : ℕ, 0 < m → ∀ g, restrict g ≠ m • Cech.classOf M.total M.N M.closedN :=
    by rw [M.normalClass]; exact noExt
  obtain ⟨φ,b,η,h,ht,he,⟨L⟩⟩ := M.toLocalModel.direction atlas hR hr toForm gauge
    hodge A restrict extend M.closedN M.power hn
  exact residue_obstruction L r D (construct X φ b η h ht he L)

end Laurent
end
end KT3

#print axioms KT3.residue_obstruction
#print axioms KT3.Laurent.power_bound_reduction
