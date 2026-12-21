import SliceRadialLeading

/-! # The common factor on the forward jets

The overlap map multiplies *all* normal coordinates by a common scalar.
Consequently, after all lower terms have been eliminated, a transverse
component of degree d+2 defines a holomorphic section of the inverse
(d+1)-st power. Non-torsion forces this section to vanish.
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
open KT3.SerreRestriction.StepTwo.ProductCover (jet_vanish)
open Radial
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n d m : ℕ}
    {D : LineAtlas i (r+1)} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y}
namespace Cover
variable (P : Cover D n U) {u : System J (Fin (r+1)) Y}


theorem forward_transition (hu : OfType A P.changes.coordinates (d+1) u)
    (L : H (r+1) →L[ℂ] ℂ)
    (prev : ∀ l y, y ∈ U l → ∀ e, e < d → ∀ b, L b = 0 → L (Term (coeffAt (u l) y e) b) = 0)
    (hj : p ∈ U j) (hk : p ∈ U k) (b : H (r+1)) (hb : L b = 0) :
    transition P.N j k p ^ (d+1) * L (Term (coeffAt (u j) p d) b) =
      L (Term (coeffAt (u k) p d) b) := by
  let t := transition P.N j k p
  let B := P.changes.coordinates
  have ht : Tendsto (fun s : ℂ => (p,s • b)) (𝓝[≠] 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds (scaled_line b).tendsto_zero
  have hy := continuous_fst.continuousAt.tendsto.comp ((B.along j k p hj hk).comp ht)
  have left := lead_part (hu.tangent k) hk d
    (y := fun s => B.base j k (p,s • b)) hy (B.first j k p hj hk b)
  have right := lead_part (hu.tangent j) hj d tendsto_const_nhds (scaled_line b)
  have err := leading_error (d := d) (hu.glue j k p hj hk) tendsto_const_nhds (scaled_line b)
  have he := lead_zero L (((left.smul t).sub right).sub err) (by
    filter_upwards [ht.eventually (P.normal_swap hj hk),
      hy.eventually ((U k).isOpen.eventually_mem hk)] with s hs hsk
    have hx : L (s • b) = 0 := by rw [map_smul,hb,smul_zero]
    have hz : L (B.normal j k (p,s • b)) = 0 := by
      change L (P.swap j k (p,s • b)).2 = 0
      rw [hs,map_smul,hx,smul_zero]
    have h₁ := part_zero L (coeffAt (u k) (B.base j k (p,s • b))) (prev k _ hsk) _ hz
    have h₂ := part_zero L (coeffAt (u j) p) (prev j _ hj) _ hx
    simp only [VectorJet.defect,map_sub,map_smul,h₁,h₂,sub_zero,B,t,sub_self])
  have hne : t ≠ 0 := transition_ne P.N j k p
  change L (t • Term (coeffAt (u k) p d) (t⁻¹ • b) - Term (coeffAt (u j) p d) b - 0) = 0 at he
  rw [sub_zero,term_scale,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  rw [← sub_eq_zero.mp he]
  change t ^ (d+1) * (t * (t⁻¹ ^ (d+2) * _)) = _
  rw [← mul_assoc,← pow_succ,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ hne)]

variable [CompactSpace Y] [ConnectedSpace Y]
    (cov : iSup U = ⊤) (nt : NonTorsion i D.inv)

include cov nt in
theorem forward_zero (hu : OfType A P.changes.coordinates m u)
    (L : H (r+1) →L[ℂ] ℂ) (d : ℕ) (hd : d < m) :
    ∀ j p, p ∈ U j → ∀ b, L b = 0 → L (Term (coeffAt (u j) p d) b) = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro j p hj b hb
    refine jet_vanish (A := A) cov P.N (P.coherent cov).closed
      (P.characters cov nt (d+1) (Nat.succ_pos _)) (fun l y => L (Term (coeffAt (u l) y d) b))
      (fun l _ hl => term_good L (hu.tangent l) hl d b) ?_ j p hj
    intro l k y hl hk
    exact P.forward_transition (hu.lower hd) L
      (fun l z hz e he => ih e he (he.trans hd) l z hz) hl hk b hb

end Cover
end
end KT3.CI

#print axioms KT3.CI.Cover.forward_transition
#print axioms KT3.CI.Cover.forward_zero
