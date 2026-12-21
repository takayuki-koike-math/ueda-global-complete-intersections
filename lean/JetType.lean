import JetOrder
import JetDivisionTwo

/-! # Systems of a given type with fixed linear terms

The index m in JetSystem counts correction steps, so the system is
of type m + 1. InfiniteType does not require a compatible sequence. -/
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


def InfiniteType (N : Edges U Torus) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ u : J → X → ℂ,
    (∀ j p, p ∈ U j → AX.Good (u j) (i.val.base p) ∧ u j (i.val.base p) = 0 ∧
      fderiv ℂ (u j ∘ (P.c j).symm) (P.z j p) =
        fderiv ℂ (P.w j ∘ (P.c j).symm) (P.z j p)) ∧
    ∀ j k p, p ∈ U j → p ∈ U k →
      (fun x => transition N j k p * u k x - u j x)
        =O[𝓝 (show X from i.val.base p)] (fun x => P.w j x ^ (l+1))

def Along (d : ℕ) (a : J → X → ℂ) : Prop :=
  ∀ j p, p ∈ U j → Order AX (i.val.base p) (P.w j) d (a j)

structure JetSystem (N : Edges U Torus) (m : ℕ) (u : J → X → ℂ) : Prop where
  good : ∀ j p, p ∈ U j → AX.Good (u j) (i.val.base p)
  linear : P.Along 2 (fun j x => u j x - P.w j x)
  glue : ∀ j k p, p ∈ U j → p ∈ U k →
    Order AX (i.val.base p) (P.w j) (m+2) (fun x => transition N j k p * u k x - u j x)

theorem jet_w (hj : p ∈ U j) : AX.Good (P.w j) (i.val.base p) :=
  Atlas.extend_good (eqn (P.frame j)) ((P.trace j p).mpr hj)

theorem jet_zero (hj : p ∈ U j) : P.w j (i.val.base p) = 0 :=
  IdealSequence.zero p ((P.trace j p).mpr hj) (P.frame j)

theorem jet_factor (hj : p ∈ U j) (hk : p ∈ U k) : AX.Good (P.factor j k) (i.val.base p) :=
  Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _
    ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩

theorem truncate_type (h : P.JetSystem N m u) (le : d ≤ m) : P.JetSystem N d u :=
  ⟨h.good,h.linear,fun j k p hj hk => (h.glue j k p hj hk).lower
    (P.jet_w hj) (Nat.add_le_add_right le _)⟩

theorem type_system (h : P.InfiniteType N) (m : ℕ) : ∃ u, P.JetSystem N m u := by
  obtain ⟨u,hu,ho⟩ := h (m+1) (Nat.succ_pos m)
  refine ⟨u,fun j p hj => (hu j p hj).1,?_,?_⟩
  · intro j p hj
    apply P.fixed_linear_term hj (hu j p hj).1
    · exact ((U j).isOpen.eventually_mem hj).mono fun y hy => (hu j y hy).2.1
    · exact ((U j).isOpen.eventually_mem hj).mono fun y hy => (hu j y hy).2.2
  · intro j k p hj hk
    exact P.order_factor hj
      (Jet.sub (Jet.mul (Jet.constant _) (hu k p hk).1) (hu j p hj).1) (ho j k p hj hk)

theorem jet_unit (h : P.JetSystem N m u) (hj : p ∈ U j) :
    ∃ a : X → ℂ, AX.Good a (i.val.base p) ∧ a (i.val.base p) = 1 ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), u j x = P.w j x * a x := by
  obtain ⟨b,hb,he⟩ := h.linear j p hj
  refine ⟨fun x => 1 + P.w j x * b x,(Jet.constant 1).add (Jet.mul (P.jet_w hj) hb),
    by dsimp only; rw [P.jet_zero hj,zero_mul,add_zero],?_⟩
  filter_upwards [he] with x hx
  change u j x - P.w j x = P.w j x ^ 2 * b x at hx
  linear_combination hx

theorem jet_origin (h : P.JetSystem N m u) (hj : p ∈ U j) : u j (i.val.base p) = 0 := by
  obtain ⟨a,_,_,he⟩ := P.jet_unit h hj
  rw [he.self_of_nhds,P.jet_zero hj,zero_mul]

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.type_system
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.truncate_type
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_unit
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.jet_origin
