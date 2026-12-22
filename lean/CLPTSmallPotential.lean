import CLPTSmall
import DescentMixed
import RealPotentialAdmissible

/-! # Real potentials representing the ambient restriction on small powers -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 47000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section
open IdealSequence HodgeGauge LaurentFamily

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ} {bx : AX.Pure (q+1)}
    (gx : Fundamental.Metric bx) (hk : gx.Kahler)

variable {J : Type} {U : J → Opens X} (cov : iSup U = ⊤)

/-- Compute the ambient unitary class using any actual local primitives. -/
theorem potential_class (a : KahlerOne.Space gx) (D : Potential U)
    (hd : Potential.Differential gx a D) :
    CLPT.gauge gx hk a = onClass X turn (Cech.classOf cov D.edge D.closed) := by
  have hh := factor_degree_one cov D.edge D.closed gx hk a
    (descends_of_mixed gx hk a D hd)
  unfold CLPT.gauge
  apply congrArg (onClass X turn)
  change (signed (realEquiv gx hk)).symm (HodgeGauge.factor⁻¹ • KahlerOne.hodge gx hk a) = _
  apply (signed (realEquiv gx hk)).injective
  rw [LinearEquiv.apply_symm_apply,signed_apply,← neg_eq_iff_eq_neg.mpr hh,
    smul_neg,inv_smul_smul₀ factor_ne]

include hk in
theorem small_potentials (adm : ∀ j, Potential.Admissible bx (U j))
    (i : A.object ⟶ AX.object) (u : Cech.Class X Torus) {k : ℕ} {c : Cech.Class Y Torus}
    (hu : pullUnit i u = k • c) {S : Set (KahlerOne.Space gx)} (hS : S ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a ∈ S, ∃ D : Potential U, Potential.Differential gx a D ∧
      onClass X turn (Cech.classOf cov D.edge D.closed) = -(m • u) ∧
      pullUnit i (onClass X turn (Cech.classOf cov D.edge D.closed)) = -((m*k) • c) := by
  obtain ⟨m,hm,a,ha,hx,hy⟩ := small_restrict_neg gx hk i u hu hS
  obtain ⟨D,hd⟩ := Potential.exists_admissible gx a hk adm
  rw [potential_class gx hk cov a D hd] at hx hy
  exact ⟨m,hm,a,ha,D,hd,hx,hy⟩

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.potential_class
#print axioms KT3.CI.CLPT.small_potentials
