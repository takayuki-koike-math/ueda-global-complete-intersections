import K2Variation
import K2Ray
import K2Discs
import K2Estimate
import K2Radial
import K2Formal
import K2Majorant

/-! # Estimate on the overlaps with the smaller cover -/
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

theorem Cover.k2_residual (P : Cover D n U)
    (hf : Formal A P.changes.coordinates F)
    (hr : ∀ j p, p ∈ U j → ∀ d (w : H (r+1)), ∃ c : ℂ, Term (blocks F j p d) w = c • w)
    (v : H r) (e : ℕ) (hj : p ∈ U j) (hk : p ∈ U k)
    {M R : ℝ} (hR : 0 < R) (hm : 1 ≤ M)
    (hd : let x := fun s : ℂ => (P.chart j).fromProd (p,s • ray v)
          let y := fun s : ℂ => ((P.chart k).toProd (x s)).1
          let b := fun s : ℂ => D.factor (P.g k) (P.g j) (x s)
          ∀ s ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ b s ∧ ‖b s‖ ≤ M ∧ y s ∈ U k ∧
            ∀ f : Y → ℂ, A.Good f (y s) → AnalyticAt ℂ (f ∘ y) s)
    {Q : PowerSeries ℝ} (h0 : pc 0 Q = 0) (hnn : ∀ l, 0 ≤ pc l Q)
    (prev : ∀ l, 1 ≤ l → l < e+2 → ∀ j p, p ∈ U j → ‖slot F v j p l‖ ≤ pc l Q) :
    ‖transition P.N j k p ^ (e+1) * sliceCoeff F j p v e - sliceCoeff F k p v e‖ ≤
      (M+1) * mass Q R⁻¹ (e+2) := by
  let x := fun s : ℂ => (P.chart j).fromProd (p,s • ray v)
  let y := fun s : ℂ => ((P.chart k).toProd (x s)).1
  let b := fun s : ℂ => D.factor (P.g k) (P.g j) (x s)
  have hb : b 0 = (transition P.N j k p)⁻¹ := by
    unfold b x
    rw [zero_smul,(P.chart j).from_zero hj,P.read hj hk,← D.t_inv (P.sub j p hj) (P.sub k p hk)]
    rfl
  have hy : y 0 = p := by
    unfold y x
    rw [zero_smul,(P.chart j).from_zero hj,(P.chart k).to_zero hk]
  have hv := variation (a := slot F v j p) (g := fun l s => slot F v k (y s) l)
    (n := e+2) (unitary P.N j k p hj hk) hb (by omega) hR hm h0 hnn
    (fun l h1 h2 => prev l h1 h2 j p hj)
    (fun s hs => ⟨(hd s hs).1,(hd s hs).2.1⟩)
    (fun l s hs => (hd s hs).2.2.2 _ (slot_good F v k (y s) hf.hol (hd s hs).2.2.1 l))
    (fun l h1 h2 s hs => prev l h1 h2 k _ (hd s hs).2.2.1) (P.k2_ray hf hr v e hj hk)
  rw [hy,slot_succ,slot_succ] at hv
  exact hv

end
end KT3.CI
#print axioms KT3.CI.Cover.k2_residual
