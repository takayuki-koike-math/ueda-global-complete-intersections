import DPVanishingJet
import K2AlignCoeff

/-! # §5. Increasing the order of a defining system by one -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet KT3.JetEquations KT3.FlatPicard
namespace KT3.CI.DP
noncomputable section
variable {Y : TopCat.{0}} {A : Atlas Y} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {N : Edges U Torus} {j k l : J} {p : Y} {m d : ℕ}

variable {D : HolomorphicCoordinates A N ι} {u v : System J ι Y}
    {V : Opens Y} {x y : PatchMap ι Y} {b : Y → Entries ι m → ℂ}

/-- Add one homogeneous term with holomorphic, variable coefficients. -/
def correct (x : PatchMap ι Y) (b : Y → Entries ι m → ℂ) : PatchMap ι Y :=
  fun p z => x p z + Term (b p) z

omit [Nonempty ι] in
theorem correct_tangent (hx : Tangent A V x)
    (hb : ∀ p, p ∈ V → ∀ a, A.Good (fun y => b y a) p) :
    Tangent A V (correct x b) := by
  intro p hp
  let c := (A.chart p).e
  let B := fun z => b (c.symm z)
  have ha (a : Entries ι m) : AnalyticAt ℂ (fun z => B z a) (c p) := hb p hp a
  have h := hx p hp
  refine ⟨?_,?_,?_⟩
  · have hf : AnalyticAt ℂ (localMap A p x) (c p,0) := h.1
    have hB := JetInverse.polyBlock_analytic (A := B) (p := c p) ha
    change AnalyticAt ℂ (localMap A p x + JetInverse.polyBlock B) (c p,0)
    exact hf.add hB
  · have hz : Term (b p) 0 = 0 := JetInverse.polyBlock_zero (fun _ : ℂ => b p) 0
    rw [correct,h.2.1,hz,zero_add]
  · have hd := JetInverse.polyBlock_derivative (A := fun _ : ℂ => b p) (p := 0)
      (fun _ => analyticAt_const)
    have he := hd.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) (0 : ι → ℂ))
    rw [ContinuousLinearMap.zero_comp] at he
    have hf := h.2.2.add he
    rw [add_zero] at hf
    exact hf

theorem correct_coeff (hx : Tangent A V x)
    (hb : ∀ p, p ∈ V → ∀ a, A.Good (fun y => b y a) p) (hp : p ∈ V) :
    (∀ e, e < m → coeffAt (correct x b) p e = coeffAt x p e) ∧
      coeffAt (correct x b) p m - coeffAt x p m = b p := by
  apply coeff_of_leading (correct_tangent hx hb) hx hp
  intro z
  refine (leading_term (tendsto_const_nhds (x := b p)) (scaled_line z)).congr ?_
  filter_upwards with t
  rw [correct,add_sub_cancel_left]

theorem correct_near (hx : Tangent A V x)
    (hb : ∀ p, p ∈ V → ∀ a, A.Good (fun y => b y a) p) (hp : p ∈ V) :
    Near (correct x b) x p m :=
  close_near (correct_tangent hx hb) hx
    (fun _ hy => coeff_close (correct_tangent hx hb) hx hy (correct_coeff hx hb hy).1) hp

/-- Vanishing of the next coefficient on every overlap improves the
estimate on a product neighborhood, including motion along the base. -/
theorem improve (hu : OfType A D.coordinates m u)
    (h : ∀ j k p, p ∈ U j → p ∈ U k → ∀ a, obstruction D m u j k p a = 0) :
    OfType A D.coordinates (m+1) u := by
  refine ⟨hu.tangent,?_⟩
  intro j k p hj hk
  apply (near_iff D hj hk).mp
  have h₁ := tangent_transport (i := j) D (hu.tangent k) le_rfl
  have h₂ := (hu.tangent j).mono (show U j ⊓ U k ≤ U j from inf_le_left)
  refine close_near h₁ h₂ (fun y hy => coeff_close h₁ h₂ hy ?_) ⟨hj,hk⟩
  intro e he
  rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he)) with hlt | rfl
  · exact close_coeff h₁ h₂ hy (near_of_type hu hy.1 hy.2).slice e hlt
  funext a
  exact (sub_eq_zero.mp (h j k y hy.1 hy.2 a)).symm

theorem advance (L : HolBundle.Object A 1) (cov : iSup U = ⊤) (hc : Coherent D)
    (hL : sheafI A.object (Cech.classOf cov N hc.closed) = Line.cl L)
    (hz : Subsingleton (Serre.Group A (Line.power (Line.dual L) (m+1)).sheaf 1))
    (hu : OfType A D.coordinates m u) :
    ∃ v, OfType A D.coordinates (m+1) v := by
  obtain ⟨B,hb,he⟩ := solve_entries L cov hc.closed hL hz (obstruction D m u)
    (obstruction_hol hu) (obstruction_closed hc hu)
  let v := fun j => correct (u j) (B j)
  have ht (j : J) : Tangent A (U j) (v j) := correct_tangent (hu.tangent j) (hb j)
  have hn (j : J) (p : Y) (hp : p ∈ U j) : Near (v j) (u j) p m :=
    correct_near (hu.tangent j) (hb j) hp
  have hv := hu.transfer ht (fun j p hp => (hn j p hp).symm)
  refine ⟨v,improve hv ?_⟩
  intro j k p hj hk a
  have hb' (i : J) (h : p ∈ U i) :
      coeffAt (v i) p m a - coeffAt (u i) p m a = B i p a :=
    congrFun (correct_coeff (hu.tangent i) (hb i) h).2 a
  have h := jet_law D (ht k) (hu.tangent k) le_rfl (hn k) hj hk a
  rw [hb' k hk] at h
  have h' := he j k p hj hk a
  unfold obstruction at h' ⊢
  linear_combination (hb' j hj) - h - h'

end
end KT3.CI.DP
#print axioms KT3.CI.DP.correct_tangent
#print axioms KT3.CI.DP.correct_coeff
#print axioms KT3.CI.DP.correct_near
#print axioms KT3.CI.DP.improve
#print axioms KT3.CI.DP.advance
