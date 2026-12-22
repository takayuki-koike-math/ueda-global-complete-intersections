import K2Residual

/-! # Exponential bound for the normalized family in each direction -/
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

open ANNS.ChapterIII.PowerSeries
open KT3.FlatPicard

variable [SecondCountableTopology Y]
    {F : Coefficients S.base (Fin (r+1))} {j₀ : Fin S.count} {p₀ : Y}

/-- The constant may depend on the direction. In every degree the only
input needed at a trivial power is the vanishing at our fixed pivot. -/
theorem k2_growth (d : ℕ) (hd : 0 < d)
    (ht : d • Intersection.restrictLine i (lineClass D.M D.inv) = 0)
    (hf : Formal A S.main.changes.coordinates F) (hj₀ : p₀ ∈ S.base j₀)
    (hc : Centered S.middle_cov (S.main.coherent S.middle_cov).closed j₀ p₀ F)
    (v : H r) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j p, p ∈ S.base j → ∀ e, ‖sliceCoeff F j p v e‖ ≤ L^(e+1) := by
  have sub (j : Fin S.count) : S.inner j ≤ S.base j := fun _ hp => S.inside j (subset_closure hp)
  have cv : iSup S.inner = ⊤ := S.inner_cov
  obtain ⟨k₀,hk₀⟩ := Opens.mem_iSup.mp (show p₀ ∈ iSup S.inner by rw [cv]; trivial)
  have hr := S.main.k2_radial S.middle_cov hf hj₀ hc
  obtain ⟨C,hC,est⟩ := S.main.torsion_mixed_estimate S.middle_cov d hd ht
  obtain ⟨R,M,hR,hM,disc⟩ := S.k2_discs v
  obtain ⟨Q,L,hL,h0,h1,hnn,step,growth⟩ := majorant
    (show 0 < C * (M+1) from mul_pos hC (by linarith)) (inv_pos.mpr hR)
  have bound (e : ℕ) : ∀ j p, p ∈ S.base j → ‖sliceCoeff F j p v e‖ ≤ pc (e+2) Q := by
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      have prev (l : ℕ) (hl : 1 ≤ l) (h : l < e+2) (j p) (hp : p ∈ S.base j) :
          ‖slot F v j p l‖ ≤ pc l Q := by
        match l with
        | 0 => omega
        | 1 => rw [slot_one,norm_one]; exact h1
        | l+2 => rw [slot_succ]; exact ih l (by omega) j p hp
      let f := fun j p => sliceCoeff F j p v e
      let B := (M+1) * mass Q R⁻¹ (e+2)
      have res (j k p) (hj : p ∈ S.base j) (hk : p ∈ S.inner k) :
          ‖transition S.main.N j k p ^ (e+1) * f j p - f k p‖ ≤ B :=
        S.main.k2_residual hf hr v e hj (sub k hk) hR hM (disc j k p hj hk) h0 hnn prev
      have hB : 0 ≤ B := (norm_nonneg _).trans (res j₀ k₀ p₀ hj₀ hk₀)
      have piv : Resonant S.middle_cov (S.main.coherent S.middle_cov).closed e →
          ∃ j p, p ∈ S.base j ∧ f j p = 0 := by
        intro he
        refine ⟨j₀,p₀,hj₀,?_⟩
        simp [f,sliceCoeff,hc e he,Term,homogeneous,block,JetEquations.coeff]
      have hol : Hol A S.base f := fun j p hp => sliceCoeff_good hf.hol hp v e
      intro j p hp
      refine (est S.inner sub cv (e+1) f B hol hB res piv j p hp).trans ?_
      unfold B
      rw [← mul_assoc]
      exact step (e+2) (by omega)
  exact ⟨L,hL,fun j p hp e => (bound e j p hp).trans (growth e)⟩

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.k2_growth
