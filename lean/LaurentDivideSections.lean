import DivisorSystem
import LaurentDivideNormal

/-! # Passing from meromorphic sections to the finite Laurent overlap

The initial overlap estimate uses the entire meromorphic sections. The
coefficient identities are taken in the base coordinates of each chart.
The remainders and the comparison of defining functions are derived here.
-/
open CategoryTheory Filter TopologicalSpace Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open scoped Topology Classical
open KT3.IdealSequence KT3.Leading
noncomputable section
namespace KT3.SerreRestriction.StepTwo.DivisorSystem
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J Q : Type} {O : J → Opens Y}
    {D : DivisorSystem i O} {F : LaurentFamily A O Q}

/-- Local holomorphic numerator of a section with poles of order at most
the given cap. The Laurent coefficients are read by iterated division. -/
structure Numerator (D : DivisorSystem i O) (F : LaurentFamily A O Q) (u : Q) (j : J)
    (p : Y) (s : X → ℂ) where
  d : ℕ
  z : Y → PolydiscSpace d
  cont : ContinuousAt z (D.base j (i.val.base p))
  f : PolydiscSpace d × ℂ → ℂ
  hol : AnalyticAt ℂ f (z (D.base j (i.val.base p)),0)
  read : ∀ᶠ x in 𝓝 (show X from i.val.base p), D.w j x ≠ 0 →
    s x = f (z (D.base j x), D.w j x) * (D.w j x)⁻¹ ^ F.cap u
  coeff : ∀ l ≤ F.cap u, ∀ᶠ y in 𝓝 (D.base j (i.val.base p)),
    F.coeff u l j y = LaurentDivide.coeff (F.cap u) f l (z y)

/-- The meromorphic input of Proposition 4.1, in the given local frames. -/
structure Meromorphic (D : DivisorSystem i O) (F : LaurentFamily A O Q) where
  sectionValue : Q → J → X → ℂ
  numerator : ∀ u j p, i.val.base p ∈ D.W j →
    Nonempty (Numerator D F u j p (sectionValue u j))
  overlap : ∀ (u : Q) (j k : J) (p : Y), i.val.base p ∈ D.W j → i.val.base p ∈ D.W k →
    (fun x => transition (F.edge u) j k p * sectionValue u k x - sectionValue u j x)
      =O[𝓝[{x | D.w j x ≠ 0}] (show X from i.val.base p)] D.w j

variable {u : Q} {j k : J} {p : Y} {s : X → ℂ}

/-- The positive-order term is the pullback of the next holomorphic
normal quotient, multiplied by the defining equation. -/
theorem Numerator.tail (N : Numerator D F u j p s) (hj : i.val.base p ∈ D.W j) :
    ∃ R : X → ℂ, ContinuousAt R (i.val.base p) ∧
      ∀ᶠ x in 𝓝 (show X from i.val.base p), D.w j x ≠ 0 →
        s x - D.term F u j x = D.w j x * R x := by
  let b := D.base j
  let T (x : X) := (N.z (b x), D.w j x)
  have hb : ContinuousAt b (i.val.base p) := (D.hol j _ hj).1
  have hw : ContinuousAt (D.w j) (i.val.base p) :=
    (Atlas.extend_good (eqn (D.frame j)) hj).continuousAt
  have ht : ContinuousAt T (i.val.base p) := (N.cont.comp hb).prodMk_nhds hw
  have hz : D.w j (i.val.base p) = 0 := IdealSequence.zero p hj (D.frame j)
  refine ⟨(LaurentDivide.shift^[F.cap u+1] N.f) ∘ T,?_,?_⟩
  · apply ContinuousAt.comp _ ht
    unfold T b
    rw [hz]
    exact (LaurentDivide.analytic_iterate N.hol _).continuousAt
  have hc : ∀ᶠ x in 𝓝 (show X from i.val.base p), ∀ l : Fin (F.cap u+1),
      F.coeff u l j (b x) = LaurentDivide.coeff (F.cap u) N.f l (N.z (b x)) :=
    eventually_all.mpr fun l => hb.tendsto.eventually (N.coeff l (Nat.le_of_lt_succ l.isLt))
  filter_upwards [N.read,hc] with x he hcx hx
  have heq : D.term F u j x = ∑ l ∈ Finset.range (F.cap u+1),
      LaurentDivide.coeff (F.cap u) N.f l (N.z (b x)) * (D.w j x)⁻¹ ^ l := by
    unfold term value
    refine Finset.sum_congr rfl fun l hl => ?_
    exact congrArg (· * (D.w j x)⁻¹ ^ l) (hcx ⟨l,Finset.mem_range.mp hl⟩)
  rw [he hx,heq,LaurentDivide.expansion (F.cap u) N.f (N.z (b x)) hx,add_sub_cancel_left]
  rfl

theorem Meromorphic.orderOne (M : D.Meromorphic F) : D.OrderOne F := by
  intro u j k p hj hk
  obtain ⟨Nj⟩ := M.numerator u j p hj
  obtain ⟨Nk⟩ := M.numerator u k p hk
  obtain ⟨Rj,hRj,hj'⟩ := Nj.tail hj
  obtain ⟨Rk,hRk,hk'⟩ := Nk.tail hk
  let L := Atlas.extend (A := AX) (W := D.W j ⊓ D.W k)
    (Descent.Frame.coeff (D.frame j) (D.frame k) inf_le_left inf_le_right)
  have hL : ContinuousAt L (i.val.base p) := (Atlas.extend_good (A := AX)
    (W := D.W j ⊓ D.W k) _ ⟨hj,hk⟩).continuousAt
  have hw : ∀ᶠ x in 𝓝 (show X from i.val.base p), D.w k x = D.w j x * L x := by
    filter_upwards [op_eq (D.frame j) (D.frame k) hj hk] with x hx
    exact hx.trans (mul_comm _ _)
  refine GeometricOverlap.glue_of_tails hL hw
    (GeometricOverlap.isBigO_of_quotient hRj hj') ?_ (M.overlap u j k p hj hk)
  apply (GeometricOverlap.isBigO_of_quotient hRk hk').mono
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  filter_upwards [self_mem_nhdsWithin,
    (op_eq (D.frame k) (D.frame j) hk hj).filter_mono nhdsWithin_le_nhds] with x hn he hzero
  exact hn (he.trans (by rw [Pi.mul_apply,show Atlas.extend (eqn (D.frame k)) x = 0 from hzero,mul_zero]))

end KT3.SerreRestriction.StepTwo.DivisorSystem
end
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.Numerator.tail
#print axioms KT3.SerreRestriction.StepTwo.DivisorSystem.Meromorphic.orderOne
