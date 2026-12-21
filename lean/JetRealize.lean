import JetApprox
import JetInverseFrame
import JetDivisionIdeal

/-! # Finite holomorphic inverses and the formal coefficient condition -/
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


def Formal (N : Edges U Torus) (f : Site U → ℕ → ℂ) : Prop :=
  CoeffHol A f ∧ ∀ m u, P.JetSystem N m u → P.Approx f m u

theorem root_approx (hf : CoeffHol A f) (m : ℕ) : P.Approx f m (P.finiteRoot f m) := by
  intro j p hj
  apply Jet.Order.of_zero
  filter_upwards [(P.finite_graph f hf m hj).1.2.2] with x he
  exact sub_eq_zero.mpr he

theorem root_agrees (hf : CoeffHol A f) (hu : P.JetSystem N m u) (ha : P.Approx f m u) :
    P.Along (m+2) (fun j x => P.finiteRoot f m j x - u j x) := by
  intro j p hj
  have hv := (P.finite_graph f hf m hj).1
  exact (Jet.poly_order (w := P.w j) (m := m) (b := P.correctionAt f j) (P.at_good hf hj)
    (hu.good j p hj) hv.1 (P.jet_origin hu hj) hv.2.1).mp
    ((ha j p hj).diff (P.root_approx hf m j p hj))

theorem root_glue (hf : CoeffHol A f) (hu : P.JetSystem N m u) (ha : P.Approx f m u)
    (hj : p ∈ U j) (hk : p ∈ U k) :
    Order AX (i.val.base p) (P.w j) (m+2)
      (fun x => transition N j k p * P.finiteRoot f m k x - P.finiteRoot f m j x) := by
  have same := P.root_agrees hf hu ha
  have hb := (same k p hk).transport (w := P.w j) (P.jet_factor hj hk)
    (((P.W j ⊓ P.W k).isOpen.eventually_mem
      (show i.val.base p ∈ P.W j ⊓ P.W k from
        ⟨(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩)).mono fun x hx => P.w_change j k x hx)
  have hc := hb.times (Jet.constant (transition N j k p))
  apply ((hu.glue j k p hj hk).diff ((same j p hj).diff hc)).congr
  exact Eventually.of_forall fun x => by dsimp; ring

theorem formal_finite (h : P.InfiniteType N) (hf : P.Formal N f) : P.FiniteSystem f N := by
  refine ⟨hf.1,?_⟩
  intro m _
  obtain ⟨u,hu⟩ := P.type_system h m
  exact ⟨P.finiteRoot f m,fun _ _ hj => (P.finite_graph f hf.1 m hj).1,
    fun j k p hj hk => (P.root_glue hf.1 hu (hf.2 m u hu) hj hk).big⟩

theorem root_system (hf : P.FiniteSystem f N) (hm : 0 < m) :
    P.JetSystem N m (P.finiteRoot f m) := by
  have hu := fun j p (hj : p ∈ U j) => (P.finite_graph f hf.hol m hj).1
  refine ⟨fun j p hj => (hu j p hj).1,?_,?_⟩
  · intro j p hj
    apply P.fixed_linear_term hj (hu j p hj).1
    · exact ((U j).isOpen.eventually_mem hj).mono fun y hy => (hu j y hy).2.1
    · exact ((U j).isOpen.eventually_mem hj).mono fun _ hy => P.finite_derivative f hf.hol m hy
  · intro j k p hj hk
    exact P.order_factor hj (Jet.sub (Jet.mul (Jet.constant _) (hu k p hk).1)
      (hu j p hj).1) (P.finiteRoot_stage f m hf hm hj hk)

theorem finite_formal [CompactSpace Y] [ConnectedSpace Y] {cov : iSup U = ⊤}
    {cl : Cech.Closed N} (hn : P.Normalized N) (nt : NoTorsion cov N cl)
    (hf : P.FiniteSystem f N) : P.Formal N f := by
  refine ⟨hf.hol,?_⟩
  intro m u hu
  by_cases h : m = 0
  · subst m
    exact P.approx_zero hu f
  exact P.approx_any hn nt (P.root_system hf (Nat.pos_of_ne_zero h)) hu hf.hol
    (P.root_approx hf.hol m)

theorem formal_ideal (h : P.InfiniteType N) (hf : P.Formal N f)
    (m : ℕ) (hj : p ∈ U j) (hk : p ∈ U k) :
    IdealOrder i (i.val.base p) (m+2)
      (fun x => transition N j k p * P.finiteRoot f m k x - P.finiteRoot f m j x) := by
  obtain ⟨u,hu⟩ := P.type_system h m
  exact (P.order_iff_ideal ((P.trace j p).mpr hj)).mp
    (P.root_glue hf.1 hu (hf.2 m u hu) hj hk)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.root_agrees
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.root_glue
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.formal_finite
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.root_system
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.finite_formal
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.formal_ideal
