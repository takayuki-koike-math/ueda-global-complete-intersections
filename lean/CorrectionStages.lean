import CorrectionBase
import CorrectionDivision

/-! # Finite inverse functions on the given charts as in Lemma 2.4 -/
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

variable (f : Site U → ℕ → ℂ)

/-- The zeroth slot is unused. Positive slot m is F_{j,m+1} on U_j. -/
def correctionAt (j : J) (x : X) (m : ℕ) :=
  readBase (fun s => f s m) j (P.projectBase j x)

def InverseAt (m : ℕ) (j : J) (p : Y) (u : X → ℂ) : Prop :=
  AX.Good u (i.val.base p) ∧ u (i.val.base p) = 0 ∧
    ∀ᶠ x in 𝓝 (show X from i.val.base p), P.w j x = u x +
      ∑ l ∈ Finset.Icc 1 m, P.correctionAt f j x l * u x ^ (l+1)

/-- Only finite inverses occur in these hypotheses. Their domains are
allowed to depend on the order. There are no analytic bounds on f. -/
structure FiniteSystem (N : Edges U Torus) : Prop where
  hol : ∀ l, 0 < l → Hol A U (readBase (fun s => f s l))
  stage : ∀ m : ℕ, 0 < m → ∃ u : J → X → ℂ,
    (∀ j p, p ∈ U j → P.InverseAt f m j p (u j)) ∧
    ∀ j k p, p ∈ U j → p ∈ U k →
      (fun x => transition N j k p * u k x - u j x)
        =O[𝓝 (show X from i.val.base p)] (fun x => P.w j x ^ (m+2))

theorem transport_inverse {m : ℕ} {u : X → ℂ} (hj : p ∈ U j) (hk : p ∈ U k)
    (hf : ∀ l, 0 < l → Hol A U (readBase (fun s => f s l)))
    (hu : P.InverseAt f m k p u) :
    FiniteInverse (P.z j p) (m+1) (fun z => f (P.indexAt j hk z))
      (P.variableAt j k) (u ∘ (P.c j).symm) := by
  have hsrc := P.inside hj
  have ht := (P.c j).tendsto_symm hsrc
  refine ⟨?_,(Atlas.good_iff (P.ambient j) hsrc).mp hu.1,?_,?_⟩
  · intro l hl
    exact P.at_chart (fun s => f s l) hk (hf l (Finset.mem_Ico.mp hl).1)
      ((P.c j).map_source hsrc) (by rw [z,(P.c j).left_inv hsrc]; exact (P.trace k p).mpr hk)
  · rw [Function.comp_apply,z,(P.c j).left_inv hsrc]
    exact hu.2.1
  · filter_upwards [ht.eventually hu.2.2,ht.eventually ((P.W k).isOpen.eventually_mem
      ((P.trace k p).mpr hk))] with z hz hx
    rw [variableAt,hz,mul_add,mul_one,Finset.mul_sum]
    have hs : Finset.Ico 1 (m+1) = Finset.Icc 1 m := by
      ext l
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    rw [hs]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [correctionAt,P.read_site _ hk hx,indexAt,Function.comp_apply,pow_succ]
    ring

theorem stages_of_system (hn : P.Normalized N) (h : P.FiniteSystem f N) :
    ∀ m, 0 < m → ∀ D ∈ P.tests hn, D.Stage f m := by
  rintro m hm _ ⟨j,k,p,hj,hk,rfl⟩
  obtain ⟨u,hu,ho⟩ := h.stage m hm
  have hl := P.transport_inverse f hj hj h.hol (hu j p hj)
  have hr := P.transport_inverse f hj hk h.hol (hu k p hk)
  have he : AnalyticAt ℂ
      (fun z => transition N j k p * u k ((P.c j).symm z) - u j ((P.c j).symm z))
      (P.z j p) := (analyticAt_const.mul hr.regular).sub hl.regular
  obtain ⟨e,ha,hg⟩ := LaurentDivide.factor_of_power he (P.variable_hol hj hj) (m := m+2)
    ((ho j k p hj hk).comp_tendsto ((P.c j).tendsto_symm (P.inside hj)))
  exact ⟨_,_,e,hl,hr,ha,hg⟩

theorem hol_of_stages (hn : P.Normalized N)
    (stages : ∀ m, 0 < m → ∀ D ∈ P.tests hn, D.Stage f m)
    (l : ℕ) (hl : 0 < l) : Hol A U (readBase (fun s => f s l)) := by
  intro j p hj
  obtain ⟨_,_,_,hf,_⟩ := stages l hl _ (P.tested hn hj hj)
  exact P.from_diagonal (fun s => f s l) hj
    (hf.coeff l (Finset.mem_Ico.mpr ⟨hl,Nat.lt_succ_self _⟩))

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.transport_inverse
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.stages_of_system
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.hol_of_stages
