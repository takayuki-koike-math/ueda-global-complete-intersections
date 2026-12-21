import FixedLaurentNumerator

/-! # Proposition 4.1 for a prescribed finite Laurent polynomial -/
open CategoryTheory Filter TopologicalSpace Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open scoped Topology Classical
open KT3.IdealSequence KT3.Leading
noncomputable section
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1450000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)

attribute [local instance] OrderedCech.has_ext
variable {cov : iSup O = ⊤} {C ρ M : ℝ}

def fixedDatum (e : Edges O Torus) (cl : Cech.Closed e)
    (hn : Cech.classOf cov e cl ≠ 0) {m : ℕ} (hm : 0 < m) (a : ℕ → J → Y → ℂ)
    (ha : ∀ l ≤ m, Hol A O (a l))
    (ho : ∀ j k p, p ∈ O j → p ∈ O k →
      (fun x => transition e j k p * value m a k (P.projectBase k x) (P.w k x) -
        value m a j (P.projectBase j x) (P.w j x))
        =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j) : P.Datum cov where
  edge := e
  closed := cl
  nontrivial := hn
  ν := m
  pos := hm
  s j x := value m a j (P.projectBase j x) (P.w j x)
  v := P.fixedNumerator m a
  hol := P.fixed_hol a ha
  pole j x _ hx := P.fixed_pole a j x hx
  overlap := ho

theorem fixed_bound (h : P.Bound cov C ρ) (e : Edges O Torus) (cl : Cech.Closed e)
    (hn : Cech.classOf cov e cl ≠ 0) {m : ℕ} (hm : 0 < m) (a : ℕ → J → Y → ℂ)
    (ha : ∀ l ≤ m, Hol A O (a l))
    (ho : ∀ j k p, p ∈ O j → p ∈ O k →
      (fun x => transition e j k p * value m a k (P.projectBase k x) (P.w k x) -
        value m a j (P.projectBase j x) (P.w j x))
        =O[𝓝[{x | P.w j x ≠ 0}] (show X from i.val.base p)] P.w j)
    (hM : 0 ≤ M) (hb : CircleBound O m a ρ M) :
    ∀ j p, p ∈ O j → ‖a 0 j p‖ ≤ C * M := by
  let D := P.fixedDatum e cl hn hm a ha ho
  have eq (l : ℕ) (hl : l ≤ m) (j : J) (p : Y) (hp : p ∈ O j) :
      D.coeff l j p = a l j p := P.fixed_read a ha hl hp
  have hcir : CircleBound O D.ν D.coeff ρ M := by
    intro j p hp w hw
    have he : KT3.PrincipalPart.part m (fun l => D.coeff (l+1) j p) w =
        KT3.PrincipalPart.part m (fun l => a (l+1) j p) w :=
      Finset.sum_congr rfl fun l hl =>
        congrArg (· * w⁻¹ ^ (l+1)) (eq (l+1) (Finset.mem_range.mp hl) j p hp)
    exact (congrArg norm he).trans_le (hb j p hp w hw)
  intro j p hp
  rw [← eq 0 (Nat.zero_le _) j p hp]
  exact h D M hM hcir j p hp

end KT3.SerreRestriction.StepTwo.ProductCover
end
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.fixedDatum
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.fixed_bound
