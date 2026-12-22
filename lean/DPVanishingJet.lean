import JetTransportGlue
import JetVectorForward
import DPVanishingCech

/-! # §5. The order m+2 obstruction on actual product-chart overlaps -/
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
    {V : Opens Y} {x y : PatchMap ι Y}

/-- A change of charts acts on the first unequal coefficient by the
negative power. The base in the second chart moves along the ray. -/
theorem jet_law (D : HolomorphicCoordinates A N ι)
    (hx : Tangent A V x) (hy : Tangent A V y) (hV : V ≤ U k)
    (h : ∀ p, p ∈ V → Near x y p m) (hj : p ∈ U j) (hp : p ∈ V) (a : Entries ι m) :
    coeffAt (transport D j k x) p m a - coeffAt (transport D j k y) p m a =
      (transition N j k p)⁻¹ ^ (m+1) * (coeffAt x p m a - coeffAt y p m a) := by
  let t := transition N j k p
  have hk := hV hp
  have h₁ := tangent_transport (i := j) D hx hV
  have h₂ := tangent_transport (i := j) D hy hV
  have he : difference t (coeffAt (transport D j k x) p m) (coeffAt x p m) =
      difference t (coeffAt (transport D j k y) p m) (coeffAt y p m) := by
    apply homogeneous_injective
    funext l z
    let w := (NormalExpansion.coordinates ι) z
    have ht := (D.along hj hk).comp
      (tendsto_const_nhds.prodMk_nhds (scaled_line w).tendsto_zero)
    have left := ray_diff (d := m) hx hy hp
      (fun r hr => close_coeff hx hy hr (h r hr).slice)
      (y := fun s => D.base j k (p,s • w))
      (continuous_fst.continuousAt.tendsto.comp ht) (D.first hj hk w)
    have right := ray_diff (d := m) h₁ h₂ (show p ∈ U j ⊓ V from ⟨hj,hp⟩)
      (fun r hr => close_coeff h₁ h₂ hr
        ((h r hr.2).map D hr.1 (hV hr.2)).slice)
      tendsto_const_nhds (scaled_line w)
    have hh := (left.smul t).unique (right.congr (by
      filter_upwards with s
      simp only [transport,t,smul_sub]))
    rw [difference_apply (transition_ne N j k p),difference_apply (transition_ne N j k p)]
    have hw := congrFun hh l
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hw
    change t * Term (coeffAt x p m) (t⁻¹ • w) l -
      Term (coeffAt (transport D j k x) p m) w l =
        t * Term (coeffAt y p m) (t⁻¹ • w) l - Term (coeffAt (transport D j k y) p m) w l
    linear_combination hw
  have ea := congrFun he a
  unfold difference at ea
  unfold t at ea
  linear_combination -ea

/-- Write the negative of the discrepancy so that adding its primitive
to the forward jet cancels the discrepancy. -/
def obstruction (D : HolomorphicCoordinates A N ι) (m : ℕ) (u : System J ι Y)
    (j k : J) (p : Y) (a : Entries ι m) : ℂ :=
  coeffAt (u j) p m a - coeffAt (transport D j k (u k)) p m a

theorem obstruction_hol (hu : OfType A D.coordinates m u) (a : Entries ι m) :
    Twist.HolPairs A U (fun j k p => obstruction D m u j k p a) := by
  intro j k p hj hk
  have hv := tangent_transport (i := j) D (hu.tangent k) le_rfl
  exact (coeff_good (hu.tangent j) hj m a).sub
    (coeff_good hv (show p ∈ U j ⊓ U k from ⟨hj,hk⟩) m a)

omit [Nonempty ι] in
theorem near_of_type (hu : OfType A D.coordinates m u) (hj : p ∈ U j) (hk : p ∈ U k) :
    Near (transport D j k (u k)) (u j) p m :=
  (near_iff D hj hk).mpr (hu.glue j k p hj hk)

theorem obstruction_closed (hc : Coherent D) (hu : OfType A D.coordinates m u)
    (a : Entries ι m) :
    Twist.Relation (negative N (m+1)) (fun j k p => obstruction D m u j k p a) := by
  intro j k l p hj hk hl
  have hu' := (hu.tangent k).mono (show U k ⊓ U l ≤ U k from inf_le_left)
  have hv := tangent_transport (i := k) D (hu.tangent l) le_rfl
  have h := jet_law D hu' hv inf_le_left
    (fun y hy => (near_of_type hu hy.1 hy.2).symm) hj ⟨hk,hl⟩ a
  have he := agree_terms (tangent_transport (i := j) D hv (show U k ⊓ U l ≤ U k from inf_le_left))
    (tangent_transport (i := j) D (hu.tangent l) le_rfl) ⟨hj,hk,hl⟩ ⟨hj,hl⟩
    (transport_comp hc hj hk hl (u l) (m+1)) m (Nat.lt_succ_self m)
  rw [he] at h
  rw [negative_transition]
  unfold obstruction
  rw [← h,sub_sub_sub_cancel_right,sub_add_sub_cancel,sub_self]

end
end KT3.CI.DP
#print axioms KT3.CI.DP.jet_law
#print axioms KT3.CI.DP.obstruction_hol
#print axioms KT3.CI.DP.near_of_type
#print axioms KT3.CI.DP.obstruction_closed
