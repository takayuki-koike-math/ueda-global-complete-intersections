import JetLeading
import JetVanish
import NormalNegative

/-! # Rigidity of normalized jets of the same type -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable {d m : ℕ} {u v : J → X → ℂ} {f g : Site U → ℕ → ℂ}
open KT3.Jet (Order)


theorem lead_transition {a : J → X → ℂ} (hn : P.Normalized N)
    (h : P.Along (d+1) a) (hj : p ∈ U j) (hk : p ∈ U k)
    (ho : Order AX (i.val.base p) (P.w j) (d+2)
      (fun x => transition N j k p * a k x - a j x)) :
    transition N j k p ^ d * P.jetLead h ⟨j,p,hj⟩ = P.jetLead h ⟨k,p,hk⟩ := by
  obtain ⟨b,hb,hb'⟩ := h k p hk
  obtain ⟨g,hg,hg'⟩ := ho
  let t := transition N j k p
  let r (x : X) := t * (P.factor j k x ^ (d+1) * b x) - P.w j x * g x
  have hr : AX.Good r (i.val.base p) :=
    Jet.sub (Jet.mul (Jet.constant t) (Jet.mul (Jet.pow (P.jet_factor hj hk) _) hb))
      (Jet.mul (P.jet_w hj) hg)
  have he : ∀ᶠ x in 𝓝 (show X from i.val.base p), a j x = P.w j x ^ (d+1) * r x := by
    filter_upwards [hb',hg',(P.W j ⊓ P.W k).isOpen.eventually_mem
      (show i.val.base p ∈ P.W j ⊓ P.W k from
        ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩)] with x h1 h2 hx
    change t * a k x - a j x = _ at h2
    rw [h1,P.w_change j k x hx,mul_pow,pow_succ (P.w j x) (d+1)] at h2
    unfold r
    linear_combination -h2
  rw [P.jet_read h hj hr he,P.jet_read h hk hb hb']
  have ht := transition_ne N j k p
  unfold r t
  rw [hn j k p hj hk,P.jet_zero hj,zero_mul,sub_zero,inv_pow,
    ← mul_assoc,← pow_succ,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht),one_mul]

def NoTorsion (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) : Prop :=
  ∀ d : ℕ, 0 < d → Cech.classOf cov (negative N d) (negative_closed cl d) ≠ 0

theorem rigid [CompactSpace Y] [ConnectedSpace Y] {cov : iSup U = ⊤}
    {cl : Cech.Closed N} (hn : P.Normalized N) (nt : NoTorsion cov N cl)
    (hu : P.JetSystem N m u) (hv : P.JetSystem N m v) :
    P.Along (m+2) (fun j x => u j x - v j x) := by
  induction m with
  | zero =>
    intro j p hj
    apply ((hu.linear j p hj).diff (hv.linear j p hj)).congr
    exact Eventually.of_forall fun x => sub_sub_sub_cancel_right _ _ _
  | succ m ih =>
    have h := ih (P.truncate_type hu (Nat.le_succ m)) (P.truncate_type hv (Nat.le_succ m))
    apply P.raise_order h
    have hz := jet_vanish cov N cl (nt (m+1) (Nat.succ_pos m)) _ (P.jet_hol h) (by
      intro j k p hj hk
      rw [readBase,dite_eq_left hj,readBase,dite_eq_left hk]
      apply P.lead_transition hn h hj hk
      apply ((hu.glue j k p hj hk).diff (hv.glue j k p hj hk)).congr
      exact Eventually.of_forall fun x => by dsimp; ring)
    rintro ⟨j,p,hj⟩
    have h0 := hz j p hj
    rwa [readBase,dite_eq_left hj] at h0

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.lead_transition
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.rigid
